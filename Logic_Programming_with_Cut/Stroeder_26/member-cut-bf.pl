% non-terminating for an infinite list as second argument not containing the first argument
%query: member(i,o).

member(X, [X | _]) :- !.
member(X, [_ | Xs]) :- member(X, Xs).
