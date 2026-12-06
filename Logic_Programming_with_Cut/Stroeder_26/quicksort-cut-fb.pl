% non-terminating
%query: qs(o,i).

qs([], []).
qs([X | Xs], Ys) :-
    part(X, Xs, Littles, Bigs),
    qs(Littles, Ls),
    qs(Bigs, Bs),
    app(Ls, [X | Bs], Ys).

part(_, [], [], []) :- !.
part(X, [Y | Xs], [Y | Ls], Bs) :-  less(X,Y), !, part(X, Xs, Ls, Bs).
part(X, [Y | Xs], Ls, [Y | Bs]) :-  part(X, Xs, Ls, Bs).

app([],X,X).
app([X|Xs],Ys,[X|Zs]) :-
    app(Xs,Ys,Zs).

less(0, s(_)).
less(s(X), s(Y)) :- less(X, Y).
