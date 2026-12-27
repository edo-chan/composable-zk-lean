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
struct Bytes {
    unsigned char const *ptr;
    unsigned len;
    expr decode() const {
        Input input{ptr, len};
        input.magic("Lean.Expr/1");
        std::vector<expr> nodes;
        nodes.reserve(len / 2);
        while (input.len) {
            if (nodes.size() >= 512) guest_stop(35);
            nodes.push_back(input.node(nodes));
        }
        if (nodes.empty()) guest_stop(36);
        return nodes.back();
    }
};

#include "types.inc"
static expr *types;
static expr premise_type(Bytes b) {
    for (unsigned i = 0; i < sizeof(cached) / sizeof(Bytes); ++i) {
        if (b.len == cached[i].len && !memcmp(b.ptr, cached[i].ptr, b.len)) return types[i];
    }
    return b.decode();
}

static type_checker::state *state;
extern "C" int initialize() {
    if (state) return 0;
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
    state = new type_checker::state(env);
    // Initialize the kernel's own cache for closed public primitives only.
    // No theorem, user input, or proof is available when the snapshot is made.
    type_checker warm(*state);
    auto zero = mk_level_zero();
    auto real = mk_const(name("Real"));
    auto inst = mk_app(mk_const(name("instHAdd"), levels{zero}), real,
                       mk_const(name{"Real", "instAdd"}));
    auto add = mk_const(name{"HAdd", "hAdd"}, levels{zero,zero,zero});
    warm.check(mk_app(add, real, real, real, inst), names());
    warm.check(mk_const(name("Nat")), names());
    warm.check(mk_const(name{"RealAnalysisI", "ConvergesTo"}), names());
    warm.check(mk_const(name{"RealAnalysisI", "CauchySequence"}), names());
    warm.check(mk_const(name("Eq"), levels{mk_succ(zero)}), names());
    warm.check(mk_Prop(), names());
    types = new expr[sizeof(cached) / sizeof(Bytes)];
    for (unsigned i = 0; i < sizeof(cached) / sizeof(Bytes); ++i) types[i] = cached[i].decode();
    emit(__lean_start, __lean_end - __lean_start);
    return 1;
}

extern "C" int check_upload(Bytes claim, Bytes proof, Bytes const *parents, unsigned count) {
    // The public proposition cannot mention any private local variable.
    auto target = claim.decode();
    if (has_loose_bvars(target)) return 0;
    local_ctx ctx;

    auto body = proof.decode();
    buffer<expr> locals;
    for (unsigned i = 0; i < count; ++i) {
        auto premise = premise_type(parents[i]);
        if (has_loose_bvars(premise) || !has_loose_bvar(body, count - i - 1)) return 0;
        // Each assumption must already be a certified proposition, with
        // exactly this closed type, in a compatible pinned environment.
        locals.push_back(ctx.mk_local_decl(state->ngen(), name(), premise, binder_info()));
    }
    // Introduce the common telescope once. The closed target cannot mention
    // citations. Only identical domains can share a local, and every domain
    // must type-check as a sort in the preceding context. A Pi ending in
    // Prop is itself a proposition. Leave unmatched binders to the kernel.
    while (is_pi(target) && is_lambda(body) && binding_domain(target) == binding_domain(body)) {
        auto domain = instantiate_rev(binding_domain(target), locals);
        if (has_loose_bvars(domain)) return 0;
        type_checker prefix(*state, ctx);
        prefix.ensure_sort(prefix.check(domain, names()), domain);
        auto x = ctx.mk_local_decl(state->ngen(), binding_name(target), domain, binding_info(target));
        locals.push_back(x);
        target = binding_body(target);
        body = binding_body(body);
    }
    target = instantiate_rev(target, locals);
    body = instantiate_rev(body, locals);
    if (has_loose_bvars(body) || has_loose_bvars(target)) return 0;
    type_checker checker(*state, ctx);
    if (checker.check(target, names()) != mk_Prop()) return 0;
    auto actual = checker.check(body, names());
    // Reduce applications in the inferred type only after checking the full
    // proof. The kernel still decides definitional equality against the goal.
    auto reduced = replace(actual, [](expr const &s, unsigned) -> optional<expr> {
        return is_head_beta(s) ? some_expr(head_beta_reduce(s)) : none_expr();
    });
    return checker.is_def_eq(reduced, target);
}
