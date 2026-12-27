#include <typeinfo>
#include <cstring>
extern "C" [[noreturn]] void guest_stop(unsigned);
extern "C" void guest_output(const char*, unsigned);
extern "C" [[noreturn]] void __wrap___cxa_throw(void*,std::type_info* t,void(*)(void*)) {
    auto nm=t->name();guest_output(nm,strlen(nm));guest_stop(31);
}
struct Input {
    const unsigned char* bytes; unsigned len;
    unsigned take() { if (!len) guest_stop(25); --len;return *bytes++; }
    name readname(unsigned depth=0) {
        if(depth>12)guest_stop(26);
        auto tag=take();
        if(!tag)return name();
        name parent=readname(depth+1);
        unsigned n=take();
        if(tag==2)return name(parent,n);
        if(tag!=1||n<1||n>64)guest_stop(27);
        char buf[65]={};
        for(unsigned i=0;i<n;i++){unsigned c=take();if(!c||c>127)guest_stop(27);buf[i]=static_cast<char>(c);}
        return name(parent,buf);
    }
    expr read(unsigned depth=0) {
        if(depth>32)guest_stop(28);
        auto tag=take();
        if(!tag)return mk_bvar(take());
        if(tag==1)return mk_Prop();
        if(tag==2) { expr f=read(depth+1);expr a=read(depth+1);return mk_app(f,a); }
        if(tag!=3&&tag!=4)guest_stop(29);
        name n=readname();
        expr ty=read(depth+1);
        expr body=read(depth+1);
        return tag==3 ? mk_lambda(n,ty,body) : mk_pi(n,ty,body);
    }
    expr unpack() {expr e=read(); if(len) guest_stop(30);return e;}
};
