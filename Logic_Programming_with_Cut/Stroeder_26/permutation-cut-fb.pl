% non-terminating for an infinite list of zeros and a finite list of ones
%query: perm(o,i).

perm([], []) :- !.
perm(Xs, [X | Ys]) :- app(X1s, [X | X2s], Xs), app(X1s, X2s, Zs), perm(Zs, Ys).

app([],X,X) :- !.
app([X|Xs],Ys,[X|Zs]) :- app(Xs,Ys,Zs).
