% non-terminating for an infinite list as first argument
%query: append3(o,o,o,i).

append([],L,L) :- !.
append([H|L1],L2,[H|L3]) :- append(L1,L2,L3).

append3(A,B,C,D) :- append(A,B,E), !, append(E,C,D).
