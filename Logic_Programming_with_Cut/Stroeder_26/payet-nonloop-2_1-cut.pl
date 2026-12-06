% non-terminating for p(g([0],[0]),[0])
%query: p(i,i).

p(X, [0]) :- !, p(g([0],[0]), X).
p(X, g(Y,Y)) :- p(X, Y).
