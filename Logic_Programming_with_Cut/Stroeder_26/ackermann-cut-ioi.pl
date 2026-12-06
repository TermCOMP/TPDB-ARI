% non-terminating for an infinite number as second argument and positive number as first argument
%query: ackermann(i,o,i).

ackermann(0,N,s(N)) :- !.
ackermann(s(M),0,Val) :- !, ackermann(M,s(0),Val).
ackermann(s(M),s(N),Val) :- ackermann(s(M),N,Val1), ackermann(M,Val1,Val).
