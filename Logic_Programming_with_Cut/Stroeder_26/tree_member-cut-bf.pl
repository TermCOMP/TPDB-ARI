% non-terminating for an infinite tree as second argument not containing the first argument
% terminating for finite inputs
%query: tree_member(i,o).

tree_member(X, tree(X, _, _)) :- !.
tree_member(X, tree(_, Left, _)) :- tree_member(X, Left), !.
tree_member(X, tree(_, _, Right)) :- tree_member(X, Right).
