# Assumptions, definitions and scope

## Methodological distinction

Formal verification distinguishes:

1. Definitions and model structure.
2. Explicit mathematical assumptions.
3. Logical consequences of those assumptions.
4. Extensions requiring additional model structure.
5. Historical and economic interpretation.

A theorem derivable from a model is not necessarily
a proposition explicitly recognized by its historical
originator.

## Assumption layers

| Layer | Main structure or assumptions | Scope |
|---|---|---|
| Comparative advantage | Positive unit labor requirements | Relative opportunity costs |
| Exchange gains | Relative price and exchange comparisons | Conditional physical gains |
| Production | Labor endowments and linear requirements | Feasible output bundles |
| Trade allocation | Net imports and physical conservation | Feasible consumption |
| Price support | Relative prices and wage-cost relations | Conditional specialization |
| Welfare | Bundle dominance and preference assumptions | Conditional improvement |
| Optimization | Consumer and producer optimality | Conditional weak Pareto efficiency |
| Compensation | Finite households and aggregate coverage | Balanced transfers |
| Generalization | Finite countries and goods | Production and pairwise cost relations |

The exact assumptions of each result are specified
in its Lean theorem signature.

This table summarizes model layers; it is not a claim
that every listed assumption is mathematically necessary
for every theorem in that layer.

## Boundary conditions

Strict gains and weak gains are distinguished.

Selected positivity assumptions are examined separately
from the stronger economically admissible domain.

Lean's totalized real division must not be confused
with the economic admissibility of zero denominators.

## Conservation and valuation

Physical trade balance is not identical to monetary
settlement or value balance.

Consumption outside domestic production possibilities
does not by itself imply a welfare improvement.

## Welfare and compensation

Preference-based conclusions require the encoded
preference and optimization assumptions.

Domestic transfer balance is distinguished from
global transfer balance.

Aggregate coverage and the existence of suitable
consumer optima are explicit conditions in the
compensation results.

Conditional weak Pareto efficiency is not equivalent
to a complete general equilibrium welfare theorem.

## Historical and theoretical attribution

The formal model provides a basis for distinguishing
logical consequences from extensions requiring new
assumptions or definitions.

A complete theorem-by-theorem historical attribution
and formal dependency-minimality audit are not claimed
in this release.

## Relation to broader general equilibrium theory

The compensation and production results provide
building blocks relevant to gains-from-trade theory.

They do not constitute complete formalizations of
general small-open-economy or global free-trade
equilibrium theorems.

The project is independent of MathEconLib.
No upstream integration or acceptance is claimed.
