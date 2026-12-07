% non-terminating for an infinite number as first argument
%query: log2(o,i).

log2(X,Y) :- log2(X,0,Y).

log2(0,I,I) :- !.
log2(s(0),I,I) :- !.
log2(s(s(X)),I,Y) :- half(s(s(X)),X1), log2(X1,s(I),Y).

half(0,0) :- !.
half(s(0),0) :- !.
half(s(s(X)),s(Y)) :- half(X,Y).
