"""Exact rational checks for the explicit M2 parameter choice, not a proof of the lemmas."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sympy as sp


def main():
    h=Q(1,2**6)
    rho=alpha=beta=Q(1,2**40)
    eps=min(Q(1,16),h/2,rho/4,beta/8,alpha/8)
    gamma=eps**6/2**40
    eta_cl=gamma**2/16
    eta=Q(1,2**601)
    kappa=h*h/320000
    tau0=kappa/96
    w=eps/64
    r=eps*eps/1024
    checks=[]
    def check(name,left,op,right):
        left,right=Q(left),Q(right)
        passed={"<=":left<=right,"<":left<right,"==":left==right,">":left>right,">=":left>=right}[op]
        if not passed:
            raise ArithmeticError(name)
        checks.append({"name":name,"left":str(left),"op":op,"right":str(right),"passed":True})
    check("positive eta",eta,">",0)
    check("bulk h strict",h,"<",Q(1,32))
    check("exceptional h",h,"<=",Q(1,4))
    check("offset bound",alpha,"<=",h/2)
    check("epsilon power",eps,"==",Q(1,2**43))
    check("gamma power",gamma,"==",Q(1,2**298))
    check("clustering power",eta_cl,"==",Q(1,2**600))
    check("clustering allowance",eta,"<=",eta_cl)
    check("order parameter domain",eta_cl,"<=",Q(1,64))
    check("order parameter error",eta_cl,"<=",gamma**2/16)
    check("degree allowance for B",eta_cl,"<=",gamma)
    check("epsilon domain",eps,"<=",Q(1,16))
    check("retained degree error",r,"<=",eps)
    check("good vertex fraction",34*gamma/(r*w*w),"<",Q(1,1024))
    check("quarter-angle exception fraction",Q(3,64)+8*gamma/eps**2,"<",Q(1,16))
    check("remaining vertices",Q(1,2)-2*gamma,">",Q(1,4))
    check("good degree",Q(1,4)-r,">",Q(1,8))
    check("cluster mass error",3*eps,"<=",rho)
    check("cluster exceptional error",4*eps,"<=",beta)
    check("mean offset bound",eps+4*eps*h/(1-4*eps),"<=",alpha/2)
    for name,value in [("eta",eta),("rho",rho),("alpha",alpha),("beta",beta)]:
        check(name+" below tau0",value,"<=",tau0)
    check("kappa exact",kappa,"==",Q(1,1310720000))
    check("tau0 exact",tau0,"==",Q(1,125829120000))
    check("repair total mass",Q(3,4)-9*tau0,">=",Q(23,32))
    check("exceptional perturbation",48*tau0,"==",kappa/2)
    check("bulk negative coefficient",Q(1,4)-22*(rho+eta),">=",Q(1,8))
    check("exceptional negative coefficient",kappa-22*alpha-4*beta,">=",kappa/2)
    check("final degree contradiction",Q(3,4)-eta,">",Q(1,4)+rho)
    check("auxiliary square bound",12*Q(17,64)**2,"<",1)
    check("ideal mass rational gap",Q(23,32)-Q(567,800),"==",Q(1,100))
    check("sqrt2 rational enclosure",Q(567,800)**2,">",Q(1,2))
    check("bulk endpoint remainder",Q(20,3)*Q(1,32)+Q(8,3)*Q(1,32)**2,"==",Q(27,128))
    check("opposite coefficient",4-26*Q(1,32)**2,"==",Q(2035,512))
    a,b,e=sp.symbols("a b e")
    expansion=8*e+16*e**2-4*a**2+8*a**2*b-2*b**2+4*a**2*b**2-4*a**4-b**4
    radicand=16*(sp.Rational(1,4)+e)**2-8*a**2*(1-b)
    if sp.expand(radicand-(1-2*a**2+b**2)**2-expansion)!=0:
        raise ArithmeticError("order-parameter polynomial identity")
    result={"scope":"EXACT_PARAMETER_LEDGER_ONLY_NOT_ANALYTIC_LEMMA_PROOF",
            "eta_exact":"1/2^601","checks":checks,
            "symbolic_order_parameter_identity":True,
            "all_checks_passed":True}
    path=Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"rational_checks":len(checks),"symbolic_identity":True,"eta":"2^-601"}))


if __name__=="__main__":
    main()
