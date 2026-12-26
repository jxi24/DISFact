"""B77 test T3 (R.15c.1). Usage: python3 b77_final_state_pole_check.py smooth|cusp|w ETA GRID   (e.g. smooth 1e-8 1).
Final-state pole D=(k'+q)^2 = e*(K- - g-) - rho^2, e=2(K+ - g+), rho=kT-gT, on the cut (k+q)^2=0.
y0 = K- - rho^2/e in [-Y,Y] (relative width ~Y/K- in e) and refines around it."""
import sys,numpy as np
kind,eta,n=sys.argv[1],float(sys.argv[2]),float(sys.argv[3])
b,a=666.742,0.299966; km=-0.2; Km=b+km; r=1.; Kp=r*r/(2*Km); u=a+Kp; Y=60.
yg=np.linspace(-Y,Y,int(800*n)+1); h=yg[1]-yg[0]
def inner(f,c,e):
    z=(c-1j*eta)/e; d=yg-z[:,None]; f0,f1=f[:,:-1],f[:,1:]; sl=(f1-f0)/h
    return -(1/e)*np.sum(sl*h+(f0-sl*d[:,:-1])*np.log(d[:,1:]/d[:,:-1]),axis=1)
def egrid(ro):
    e0=ro*ro/Km; N=lambda k:max(int(k*n),4)
    band=ro*ro/(Km-np.linspace(-Y,Y,N(120)))
    t=np.geomspace(Y/Km,.999,N(24)); lo=e0*(1-t); hi=e0*(1+np.geomspace(Y/Km,1.8/e0+2,N(50)))
    far=np.geomspace(1e-12,e0*1e-3,N(8)) if e0*1e-3>1e-12 else np.array([])
    pos=np.unique(np.concatenate([far,lo,band,hi])); return pos[(pos>0)&(pos<1.8)]
lr=np.linspace(np.log(1e-4),np.log(3.5),int(40*n)+1); rm=np.exp((lr[1:]+lr[:-1])/2); rw=rm**2*np.diff(lr); nth=int(4*n); tot=0.
for ro,wro in zip(rm,rw):
    pos=egrid(ro); neg=np.geomspace(1e-9,1.8,int(60*n))
    for sg,ee in ((1,pos),(-1,neg)):
        E0=(ee[1:]+ee[:-1])/2; dE=np.diff(ee); gp=Kp-sg*E0/2; ok=(u-gp>1e-9)&(abs(gp)<1); E=sg*E0[ok]; dE=dE[ok]; gp=gp[ok]; w=u-gp
        c=E*Km-ro**2; y0=c/E
        for th in (np.arange(nth)+.5)*np.pi/nth:
            gT2=(r-ro*np.cos(th))**2+(ro*np.sin(th))**2
            f=np.exp(-.5*np.sqrt(1+(2*gp[:,None]*yg-gT2)**2)-.5*np.sqrt(1+(2*w[:,None]*(km-yg)-ro**2)**2)-gT2/2-ro**2/2)
            if kind=='cusp': f=f*(1+np.abs(np.clip(yg-y0[:,None],-1,1))**.3)
            if kind=='w': f=f*w[:,None]**-.7
            tot+=np.sum(np.abs(inner(f,c,E))*dE/2)*wro*2*np.pi/nth
print("%-7s eta=%.0e n=%.1f  J=%.4f"%(kind,eta,n,tot*Km))
