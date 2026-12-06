% non-terminating for an infinite list as first argument
%query: append(o,o,o).

append([],L,L) :- !.
append([H|L1],L2,[H|L3]) :- append(L1,L2,L3).
