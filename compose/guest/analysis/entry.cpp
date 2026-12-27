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
using namespace lean;
extern "C" lean_object *probe_empty(lean_object *);
extern "C" void stage(unsigned);
extern "C" void lean_generated_init();
#include "decode.h"
extern "C" int probe(unsigned char const* imports, unsigned ilen, unsigned char const* claim, unsigned clen, unsigned char const* witness, unsigned wlen) {
    initialize_alloc();
    initialize_debug();
    initialize_object();
    initialize_thread();
    stage(1);
    lean_generated_init();
    stage(2);
    initialize_name();
    initialize_name_generator();
    initialize_level(); initialize_expr(); initialize_declaration(); initialize_type_checker(); initialize_environment(); initialize_local_ctx(); initialize_inductive(); initialize_quot();
    stage(3);
    environment env=Input{imports,ilen}.imports(); stage(6);
    expr ty = Input{claim,clen}.expressions().back();
    expr body = Input{witness,wlen}.expressions().back();
    stage(4);
    name n("chain");
    auto result=env.add(mk_theorem(n,names(),ty,body),true);
    stage(5);
    return result.find(n) ? 1 : 0;
}
