#include <typeinfo>
#include <cstring>
#include <vector>
extern "C" [[noreturn]] void guest_stop(unsigned);
extern "C" void guest_output(const char*, unsigned);
extern "C" lean_object *lean_environment_add(lean_object *, lean_object *);
extern "C" [[noreturn]] void __wrap___cxa_throw(void*,std::type_info* t,void(*)(void*)) {
    auto nm=t->name(); guest_output(nm,strlen(nm)); guest_stop(31);
}

// Lean.Expr/1, see analysis/Replay.lean. Only the witness is private input.
// Backward references preserve sharing without permitting cycles or raw pointers.
struct Input {
    const unsigned char *bytes;
    unsigned len;

    const unsigned char *take(unsigned n) {
        if (n>len) guest_stop(25);
        auto p=bytes; bytes+=n; len-=n; return p;
    }
    void magic(const char *prefix) {
        unsigned n=strlen(prefix);
        if (memcmp(take(n),prefix,n)) guest_stop(26);
    }
    unsigned number() {
        unsigned value=0;
        for (unsigned shift=0; shift<=28; shift+=7) {
            unsigned b=*take(1);
            if (shift==28 && b>15) guest_stop(27);
            value|=(b&127)<<shift;
            if (b<128) {
                if (shift && !b) guest_stop(27);
                return value;
            }
        }
        guest_stop(27);
    }
    unsigned bounded(unsigned limit) {
        auto x=number();
        if (x>limit) guest_stop(28);
        return x;
    }
    void string(char *buf) {
        unsigned n=bounded(1024);
        auto p=take(n);
        if (memchr(p,0,n)) guest_stop(29);
        memcpy(buf,p,n); buf[n]=0;
    }
    name readname() {
        unsigned tags[64], size=0;
        while (auto kind=bounded(2)) {
            if (size==64) guest_stop(30);
            tags[size++]=kind;
        }
        name out;
        while (size) {
            if (tags[--size]==2) out=name(out,number());
            else { char buf[1025]; string(buf); out=name(out,buf); }
        }
        return out;
    }
    names namelist() {
        std::vector<name> items;
        for (unsigned n=bounded(1024);n;--n) items.push_back(readname());
        return names(items.begin(),items.end());
    }
    level universe(unsigned depth=0) {
        if (depth>48) guest_stop(32);
        auto tag=bounded(4);
        if (!tag) return mk_level_zero();
        if (tag==4) return mk_univ_param(readname());
        auto u=universe(depth+1);
        if (tag==1) return mk_succ(u);
        auto v=universe(depth+1);
        return tag==2 ? mk_max_core(u,v) : mk_imax_core(u,v);
    }
    expr const &ref(std::vector<expr> const &nodes) {
        unsigned i=number();
        if (i>=nodes.size()) guest_stop(33);
        return nodes[i];
    }
    expr node(std::vector<expr> const &nodes) {
        auto tag=bounded(10);
        switch(tag) {
        case 0: return mk_bvar(bounded(65535));
        case 1: return mk_sort(universe());
        case 2: {
            auto n=readname();
            std::vector<level> ls;
            for (unsigned i=bounded(64);i;--i) ls.push_back(universe());
            return mk_const(n,levels(ls.begin(),ls.end()));
        }
        case 3: {
            auto &fn=ref(nodes);
            return mk_app(fn,ref(nodes));
        }
        case 4: case 5: {
            auto n=readname();
            auto b=static_cast<binder_info>(bounded(3));
            auto &t=ref(nodes);
            auto &v=ref(nodes);
            return tag==4 ? mk_lambda(n,t,v,b) : mk_pi(n,t,v,b);
        }
        case 6: {
            auto n=readname();
            bounded(1); // The non-dependent flag is an elaborator hint.
            auto &t=ref(nodes);
            auto &v=ref(nodes);
            return mk_let(n,t,v,ref(nodes));
        }
        case 7: return mk_lit(literal(number()));
        case 8: { char buf[1025]; string(buf); return mk_lit(literal(buf)); }
        case 9: {
            // Metadata is transparent to the kernel. Never interpret it as code.
            for (unsigned n=bounded(128);n;--n) {
                readname();
                switch(bounded(4)) {
                case 0: case 4: { char buf[1025]; string(buf); break; }
                case 1: bounded(1); break;
                case 2: readname(); break;
                case 3: number(); break;
                }
            }
            return ref(nodes);
        }
        case 10: {
            auto n=readname();
            auto i=bounded(65535);
            return mk_proj(n,i,ref(nodes));
        }
        }
        guest_stop(34);
    }
    std::vector<expr> expressions() {
        magic("Lean.Expr/1");
        std::vector<expr> nodes;
        while (len) {
            if (nodes.size()>=65536) guest_stop(35);
            nodes.push_back(node(nodes));
        }
        if (nodes.empty()) guest_stop(36);
        return nodes;
    }
    constant_info imported(std::vector<expr> const &nodes) {
        auto n=readname();
        auto params=namelist();
        auto &ty=ref(nodes);
        switch (bounded(7)) {
        case 0: return constant_info(mk_axiom(n,params,ty));
        case 1: {
            auto &body=ref(nodes);
            unsigned hint=bounded(2);
            auto hints=hint==2 ? reducibility_hints::mk_regular(number()) :
                hint ? reducibility_hints::mk_abbreviation() : reducibility_hints::mk_opaque();
            return constant_info(definition_val(n,params,ty,body,hints,definition_safety::safe,namelist()));
        }
        // Lean can unfold theorem values during conversion. Preserve the imported bodies.
        case 2: {
            auto &value=ref(nodes);
            auto th=theorem_val(n,params,ty,value,namelist());
            return constant_info(declaration(mk_cnstr(static_cast<unsigned>(declaration_kind::Theorem),th)));
        }
        case 3: {
            auto &value=ref(nodes);
            auto op=opaque_val(n,params,ty,value,false,namelist());
            return constant_info(declaration(mk_cnstr(static_cast<unsigned>(declaration_kind::Opaque),op)));
        }
        case 4: return constant_info(quot_val(n,params,ty,static_cast<quot_kind>(bounded(3))));
        case 5: {
            unsigned p=number(), indices=number();
            auto all=namelist(), ctors=namelist();
            unsigned nested=number(), rec=bounded(1), refl=bounded(1);
            return constant_info(inductive_val(n,params,ty,p,indices,all,ctors,nested,rec,false,refl));
        }
        case 6: {
            auto parent=readname();
            unsigned i=number(), p=number(), fields=number();
            return constant_info(constructor_val(n,params,ty,parent,i,p,fields,false));
        }
        case 7: {
            auto all=namelist();
            unsigned p=number(), indices=number(), motives=number(), minors=number();
            std::vector<recursor_rule> rules;
            for (unsigned i=bounded(1024);i;--i) {
                auto ctor=readname();
                unsigned fields=number();
                rules.emplace_back(ctor,fields,ref(nodes));
            }
            return constant_info(recursor_val(n,params,ty,all,p,indices,motives,minors,
                recursor_rules(rules.begin(),rules.end()),bounded(1),false));
        }
        }
        guest_stop(37);
    }
    // This stream must be pinned in the program image, NEVER read from a witness.
    environment imports() {
        magic("Lean.Env/2");
        auto size=number();
        auto nodes=Input{take(size),size}.expressions();
        environment env(probe_empty(box(0)));
        for (unsigned i=bounded(8192);i;--i) {
            auto info=imported(nodes);
            env=environment(lean_environment_add(env.to_obj_arg(),info.to_obj_arg()));
        }
        if (len) guest_stop(38);
        return env;
    }
};
