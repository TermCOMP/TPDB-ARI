% non-terminating for an infinite tree as first argument
%query: minimum(o,i).

minimum(tree(X, void, _), X) :- !.
minimum(tree(_, Left, _), X) :- minimum(Left, X).
