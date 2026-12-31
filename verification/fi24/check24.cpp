#include <array>
#include "tester.h"
int main(){Fischer t;auto old=rng24;
 {Acts s(t,t.f);s.orders();s.check3();}
 rng24=old;{Acts s(t,t.n);s.orders();s.check2();}
 cout<<"pair and line checks passed"<<endl;
}
