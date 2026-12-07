% non-terminating for an infinite list as second argument not containing the first element of the first argument
%query: subset(i,o).

subset([], _) :- !.
subset([X | Xs], Ys) :- member(X, Ys), !, subset(Xs, Ys).

member(X, [X | _]) :- !.
member(X, [_ | Xs]) :- member(X, Xs).
