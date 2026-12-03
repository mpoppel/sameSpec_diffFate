from lib import *
from sklearn.linear_model import LogisticRegression
from sklearn.model_selection import StratifiedKFold
from sklearn.metrics import roc_auc_score
rows=[]
for f in ('serial','serial_uniform'):
    d=np.load(f'/tmp/nb21/{f}.npz'); L=d['L']; Us=d['Us']; loss=d['loss']
    for r in range(L.shape[0]):
        conv_step = np.argmax(L[r]<=1e-6) if (L[r]<=1e-6).any() else None
        for snap in (25,50):
            if loss[r,snap] <= 1e-6: continue
            W=[Us[r,snap,l,0] for l in range(25)]; Jc=coefJ(W); s=np.linalg.svd(Jc,compute_uv=False)
            Pi=Pi_of(W); c=cE(W)
            rows.append(dict(src=f,run=r,snap=snap,y=int(conv_step is not None),rho=rho(Jc,24),kappa=s[-1]/s[0],Pi=Pi,ratio=Pi/(2*c),cE=c,p_rel=d['p_rel'][r,snap],loss=loss[r,snap]))
import pandas as pd
D=pd.DataFrame(rows); D.to_csv('nb21_metrics.csv',index=False)
def cvauc(X,y):
    out=[]
    for rep in range(20):
        sk=StratifiedKFold(5,shuffle=True,random_state=rep); p=np.zeros(len(y))
        for tr,te in sk.split(X,y):
            m=LogisticRegression().fit(X[tr],y[tr]); p[te]=m.predict_proba(X[te])[:,1]
        out.append(roc_auc_score(y,p))
    return np.mean(out)
for snap in (25,50):
    S=D[D.snap==snap]; y=S.y.values
    print(f'snap {snap}k n={len(S)} converge later {y.sum()}')
    for cols in (['p_rel'],['rho'],['kappa'],['Pi'],['ratio'],['cE'],['loss'],['Pi','rho'],['Pi','kappa']):
        X=np.log10(np.abs(S[cols].values)+1e-300)
        print('   ',' + '.join(cols).ljust(12), f'{cvauc(X,y):.2f}')
    print('   rank corr (Spearman):', S[['rho','kappa','Pi','ratio','p_rel']].corr(method='spearman').round(2).to_string().replace('\n','\n    '))
