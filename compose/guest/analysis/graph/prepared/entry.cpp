// The linker isolates C++ globals and their address-stable heap from the VM,
// including Rust's random memory salt. No guest input is read during preparation.
extern "C" void *const frozen[2];
#include "runtime/alloc.h"
#include "runtime/debug.h"
#include "runtime/thread.h"
#include "runtime/object.h"
#include "util/name.h"
#include "util/name_generator.h"
#include "kernel/init_module.h"
#include "kernel/inductive.h"
#include "kernel/quot.h"
#include "kernel/environment.h"
#include "kernel/type_checker.h"
#include "kernel/declaration.h"
#include "kernel/instantiate.h"
#include "kernel/replace_fn.h"
using namespace lean;
extern "C" lean_object *probe_empty(lean_object *);
extern "C" void lean_generated_init();
#include "decode.h"

extern "C" unsigned char __lean_start[], __lean_end[];
extern "C" void emit(void const *, unsigned);
alignas(4096) static unsigned char arena[262144] __attribute__((section(".lean_arena")));
extern "C" unsigned char *guest_heap() { return arena; }
static const unsigned char statement[] = {
#include "statement.inc"
};

struct Context {
    type_checker::state state;
    local_ctx lctx;
    buffer<expr> locals;
    expr target;
    std::vector<expr> nodes;
    std::vector<expr> domains;
    unsigned prefix_bytes;
    type_checker *checker;
    explicit Context(environment const &env) : state(env) {}
};
static Context *context;

// Open the public forall telescope using the same local variables for the
// theorem and submitted body. Check the whole type in the original environment.
extern "C" int initialize() {
    if (context) return 0;
    initialize_alloc();
    initialize_debug();
    initialize_object();
    initialize_thread();
    lean_generated_init();
    initialize_name();
    initialize_name_generator();
    initialize_level();
    initialize_expr();
    initialize_declaration();
    initialize_type_checker();
    initialize_environment();
    initialize_local_ctx();
    initialize_inductive();
    initialize_quot();

    environment env(static_cast<lean_object *>(frozen[0]), true);
    context = new Context(env);
    auto &c = *context;
    Input src{statement, sizeof(statement)};
    src.magic("Lean.Expr/1");
    std::vector<unsigned> ends;
    while (src.len) {
        c.nodes.push_back(src.node(c.nodes));
        ends.push_back(sizeof(statement) - src.len);
    }
    if (c.nodes.empty()) guest_stop(54);
    c.target = c.nodes.back();
    type_checker check(env);
    check.ensure_sort(check.check(c.target, names()), c.target);
    if (!check.is_prop(c.target)) guest_stop(55);
    unsigned keep = 0;
    while (is_pi(c.target)) {
        expr domain = binding_domain(c.target);
        c.domains.push_back(domain);
        unsigned i = 0;
        while (i < c.nodes.size() && !is_eqp(c.nodes[i], domain)) ++i;
        if (i == c.nodes.size()) guest_stop(56);
        if (i >= keep) keep = i + 1;
        auto opened = instantiate_rev(domain, c.locals);
        auto var = c.lctx.mk_local_decl(c.state.ngen(), binding_name(c.target),
                                        opened, binding_info(c.target));
        c.locals.push_back(var);
        c.target = binding_body(c.target);
    }
    if (keep == 0) guest_stop(57);
    c.target = instantiate_rev(c.target, c.locals);
    c.checker = new type_checker(c.state, c.lctx);
    if (!c.checker->is_prop(c.target)) guest_stop(58);
    c.prefix_bytes = ends[keep - 1];
    c.nodes.resize(keep);
    emit(__lean_start, __lean_end - __lean_start);
    return 1;
}

// The canonical Lean.Expr/1 encoding shares the public binder domains.
// Compare the bytes before reusing any nodes. Decode the entire private tail.
extern "C" int probe(unsigned char const *, unsigned, unsigned char const *, unsigned,
                     unsigned char const *proof, unsigned size) {
    auto &c = *context;
    if (size <= c.prefix_bytes || memcmp(proof, statement, c.prefix_bytes)) return 0;
    Input src{proof + c.prefix_bytes, size - c.prefix_bytes};
    c.nodes.reserve(c.nodes.size() + src.len / 2 + 1);
    while (src.len) c.nodes.push_back(src.node(c.nodes));
    expr body = c.nodes.back();
    if (has_loose_bvars(body)) return 0;
    for (auto const &domain : c.domains) {
        if (!is_lambda(body) || !is_eqp(binding_domain(body), domain)) return 0;
        body = binding_body(body);
    }
    auto opened = instantiate_rev(body, c.locals);
    if (has_loose_bvars(opened)) return 0;
    auto actual = c.checker->check(opened, names());
    // Only reduce the type of the already checked term. Lean still makes
    // the final definitional equality decision against the public goal.
    auto reduced = replace(actual, [](expr const &s, unsigned) -> optional<expr> {
        return is_head_beta(s) ? some_expr(head_beta_reduce(s)) : none_expr();
    });
    return c.checker->is_def_eq(reduced, c.target);
}
