% non-terminating for an infinite list of zeros as first argument and a list containing zero as second argument
%query: subset(o,i).

subset([], _) :- !.
subset([X | Xs], Ys) :- member(X, Ys), !, subset(Xs, Ys).

member(X, [X | _]) :- !.
member(X, [_ | Xs]) :- member(X, Xs).
