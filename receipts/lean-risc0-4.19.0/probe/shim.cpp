#include "runtime/object.h"
#include "runtime/stackinfo.h"
#include "kernel/type_checker.h"
#include "util/options.h"
#include <cstddef>
#include <stdint.h>
extern "C" [[noreturn]] void guest_stop(unsigned);
extern "C" void guest_output(const char*, unsigned);
extern "C" void *guest_heap();
extern "C" {
void *__dso_handle = nullptr;
unsigned __atomic_fetch_add_4(volatile void* p,unsigned n,int){auto v=(volatile unsigned*)p; auto old=*v; *v=old+n; return old;}
unsigned __atomic_fetch_sub_4(volatile void* p,unsigned n,int){auto v=(volatile unsigned*)p; auto old=*v; *v=old-n; return old;}
unsigned __atomic_exchange_4(volatile void* p,unsigned n,int){auto v=(volatile unsigned*)p; auto old=*v; *v=n; return old;}
int _gettimeofday(void*,void*){return -1;}
int _getpid(){return 1;}
int _kill(int,int){guest_stop(10);}
void _exit(int){guest_stop(11);}
int _fstat(int,void*){return -1;}
int _isatty(int){return 0;}
int _lseek(int,int,int){return -1;}
int _read(int,void*,int){return -1;}
int _write(int fd,const char* b,int n){ if ((fd==1||fd==2) && n>=0) {guest_output(b,n);return n;}return -1;}
int _close(int){return -1;}
static char *base;
static ptrdiff_t top;
void *_sbrk(ptrdiff_t inc) {
    if(!base)base=(char*)guest_heap();
    if(inc > 8388608-top || inc < -top)guest_stop(12);
    void *out=base+top; top+=inc;return out;
}
}
namespace lean {
size_t get_available_stack_size() { uintptr_t sp;asm volatile("mv %0, sp":"=r"(sp)); return sp>0x10000? sp-0x10000:0; }
void save_stack_info(bool) { if(get_available_stack_size()<131072) guest_stop(14); }
void check_stack(const char*) { save_stack_info(true); }
void check_memory(const char*) { if(top>=8388608) guest_stop(15); }
namespace ir {
object* run_boxed_kernel(environment const &, options const &, name const &, unsigned, object **) {guest_stop(16);}
}
expr mk_bool_false(){guest_stop(17);}
expr mk_bool_true(){guest_stop(18);}
extern "C" obj_res lean_io_eprintln(obj_arg, obj_arg) { guest_stop(19); }
extern "C" lean_obj_res lean_st_ref_get(b_lean_obj_arg ref,lean_obj_arg){
    auto v=lean_to_ref(ref)->m_value;
    if(!v)guest_stop(20);
    inc(v);return lean_io_result_mk_ok(v);
}
}
