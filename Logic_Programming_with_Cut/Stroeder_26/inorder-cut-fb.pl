% non-terminating for an infinite tree as first argument
%query: in_order(o,i).

in_order(void, []) :- !.
in_order(tree(X, Left, Right), Xs) :-
    in_order(Left, Ls),
    in_order(Right, Rs),
    app(Ls, [X | Rs], Xs).

app([],X,X) :- !.
app([X|Xs],Ys,[X|Zs]) :- app(Xs,Ys,Zs).
