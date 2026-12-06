% non-terminating for an infinite list as second argument
%query: p(o,o,o).

p(X,Y,Z) :- append([X|Y],Z,Y).
append([],Y,Y) :- !.
append([H|Xs],Ys,[H|Zs]) :- append(Xs,Ys,Zs).
