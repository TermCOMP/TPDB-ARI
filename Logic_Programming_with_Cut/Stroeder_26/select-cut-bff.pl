% non-terminating for an infinite list as second argument not containing the first argument
%query: select(i,o,o).

select(X, [X | Xs], Xs) :- !.
select(X, [Y | Xs], [Y | Zs]) :- select(X, Xs, Zs).
