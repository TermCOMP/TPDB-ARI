% terminating
%query: minimum(i,o).

minimum(tree(X, void, _), X) :- !.
minimum(tree(_, Left, _), X) :- minimum(Left, X).
