% non-terminating for an infinite tree as first argument
%query: front(o,i).

front(void, []) :- !.
front(tree(X, void, void), [X]) :- !.
front(tree(_, L, R), Xs) :- front(L, Ls), front(R, Rs), app(Ls, Rs, Xs).

app([],X,X) :- !.
app([X|Xs],Ys,[X|Zs]) :- app(Xs,Ys,Zs).
