# What the Lean proofs establish

Amos Jay Maley and ChatGPT 6.3 (AI collaborator) · Companion 1.0

## A finite experiment with one extra equation

The experiment specifies preparations, transformations on a common system, and terminal measurements. A model assigns a probability measure to each preparation, a Markov kernel to each transformation, and measurable response probabilities to each outcome. It must reproduce every measured cell, preserve the specified real linear identities within each primitive family, and represent the bypass by the identity.

A **preparation action** says that pushing a particular input law through a specified kernel gives the law of an independently named preparation. Equality of the two laws means agreement on every measurable event. The terminal menu alone may fail to distinguish different laws.

The reduction constructs an experiment from a probabilistic automaton with a finite nonempty alphabet. Its register has a normalized start, stochastic letters, an absorbing rejecting coordinate, a linear score in [0,1] on probability vectors and a cutpoint strictly between zero and one. A decoder and the letters have distinct reset labels. In the full experiment their actions are specified on a diluted register basis and on the sink. The relaxed comparison omits only the decoder action at the rejecting coordinate. The observed probabilities and primitive identities are identical in both comparisons.

All names below use the prefix `OC22.` except the root namespaces `Midpoint` and `Profiles`.

## Safety and physical realizability

| Entry point | Checked conclusion |
| --- | --- |
| [PTM.model_iff](OC22/Endpoint.lean) | The full model exists exactly when every finite word, including the empty word, scores at most the cutpoint. |
| [PTM.comparison](OC22/Endpoint.lean) | For the same experiment, a finite stochastic background certificate always exists. That witness violates the omitted equation. |
| [PTM.physical_PCP](OC22/Endpoint.lean), `physical_alphabet` | A full model for the compiled experiment exists exactly when the input Post correspondence problem has no solution. |
| [PTM.physical_refute](OC22/Endpoint.lean) | On correctly presented machine data, exhaustive rational word search finds a strict crossing exactly when there is no full model. |
| [PTM.no_family_decider](OC22/Endpoint.lean) | A conditional impossibility transfer takes PCP undecidability for a chosen program class and closure under the displayed preprocessing and Boolean negation as hypotheses. |

**Physical data.** [Background](OC22/Background.lean) proves positivity and normalization of the preparations and effects, the Born pairing, and the channel actions and sink fixings. `Data.choi_certificate` checks symmetry, positivity on the real and imaginary vector parts, and the identity output partial trace. The interpretation as complex completely positive trace-preserving channels uses the standard Choi criterion. The formalization works at the matrix-entry level. `Data.prep_iff`, `effect_iff` and `channel_iff` identify the physical and table-derived primitive relations for this family.

**Necessity.** [Experiment](OC22/Experiment.lean) defines the literal model. [Gate](OC22/Measurable.lean) specifies probability rows and measurable expectations of every measurable effect valued in [0,1], including indicators. The usual equivalence to the setwise kernel convention uses simple-function approximation. [Extension](OC22/Extension.lean) gives a linear map on the signed preparation span without imposing positivity on extrapolated vectors. [Axis](OC22/Axis.lean), [Forced](OC22/Forced.lean) and [Necessity](OC22/Necessity.lean) recover the signed test. [Core](OC22/Core.lean) propagates it through arbitrary words. The first list element acts first. The proof requires no measured cells for longer words, no finite hidden-space bound and no deterministic responses.

**Sufficiency.** [Tree](OC22/Tree.lean), [Register](OC22/Register.lean) and [Countable](OC22/Countable.lean) construct a countable witness with normalized weights, letter removal, decoder, resets, sink and stochastic readout. [Match](OC22/Match.lean) proves the cell and identity equations. [Atomic](OC22/Atomic.lean) implements countable measures and kernels. [Existence](OC22/Existence.lean) constructs the full model. [Signs](OC22/Signs.lean) and [Reduction](OC22/Reduction.lean) expose the intermediate measurable equivalence. The existential predicate ranges over Lean's `Type`. Necessity works in arbitrary universes, and the countable witness fits in `Type`.

**Computability boundary.** [Source](OC22/Source.lean) proves finite-alphabet recoding, strict acceptance for reversed tile sequences and the rational compiler. The empty input scores one half. Six bits give 64 states and a rejecting state gives 65. [Padding](OC22/Padding.lean) preserves scores. For k letters the padded construction has 66 + k register coordinates and Hilbert dimension 69 + k. The decoder uses the original rejecting coordinate, the letters use fresh coordinates and one spare coordinate is unused.

The computability-theoretic source theorem, general machine coding, and rational serialization of arbitrary physical experiments are outside this development. See [Forster, Heiter and Smolka](https://arxiv.org/abs/1711.07023v2) for the external PCP reductions. The manuscript's co-c.e. classification and dimension-eleven specialization are separate arguments. The latter uses [Rote, MFCS 2025, Theorem 1(b)](https://doi.org/10.4230/LIPIcs.MFCS.2025.86) and a different machine.

## The error of one omitted action

Assume in addition that the rejecting coordinate starts at zero and that every letter preserves its mass. Let ℓ be the cutpoint and V the supremum of word scores. With every background action exact, [Opt.minimum](OC22/Minimum.lean) proves that the least event total variation between the actual decoder output and the named target is

$$
\frac{\ell}{32(1-\ell)}\max\{V-\ell,0\}.
$$

[Extract](OC22/Extract.lean) derives the lower bound on arbitrary measurable spaces. The relaxed record supplies the actual pushforward as a probability law agreeing with composition on all measurable effects. Standard integration gives such a law for a kernel. The general conversion to the record fields is outside the formalization. Agreement on the observed readouts follows from the table.

[Conditional](OC22/Conditional.lean) proves the product test, variation bounds, propagation and scalar optimization. Its intermediate `measurable_minimum` takes implementation and extraction hypotheses. The final `Opt.minimum` works directly with the physical comparison. [Adjusted](OC22/Adjusted.lean), [Reference](OC22/Reference.lean), [OptimalLift](OC22/OptimalLift.lean), [OptimalAction](OC22/OptimalAction.lean) and [OptimalModel](OC22/OptimalModel.lean) implement the countable optimizer. [Cost](OC22/Cost.lean) proves its exact error. Attainment requires no maximizing word.

[Opt.gap](OC22/Minimum.lean) proves the alternatives 0 and 1/64 at cutpoint 1/2 given bounded block probabilities, a comparison probability strictly between zero and one, and equality of the acceptance range with that of finite trial lists. The trial amplification is proved. The delimiter automaton, its range equivalence, rational encoding and final undecidability transfer are manuscript arguments. See [Fijalkow, Theorem 1.1 and Figure 2](https://doi.org/10.1145/3157831.3157833) for the value problem.

## Further checked results and limits

- **Joint action error.** [Grid](OC22/Grid.lean) starts from joint measures and a supplied measurable decomposition satisfying `Split`. It verifies the coupling on and off the diagonal, preservation of moments, stochastic recovery including zero rows, and reverse embedding. For n preparations and mesh 1/N, `Grid.Problem.theorem_two` bounds the difference of the two infima by n/N given baseline feasibility. `certificate_criterion` gives an all-resolution test under closed compact sublevel hypotheses. The compact pushforward, disintegration, topological hypotheses, rational mesh construction, effective LP solver and computability conclusions remain outside the proofs.
- **Two actions.** [Rotation](OC22/Rotation.lean) takes the measured scores, density conditions and two reweighting equations of a common joint law as inputs. It derives stationarity and rigidity. `irrational_atomless` proves that every positive measurable set of the phase law and reference law splits into smaller positive pieces. `rational_obstruction` gives a finite cardinality lower bound equal to the reduced denominator. The physical construction, extraction of the aggregate data and existence bounds are manuscript results. General decidability for exactly two actions remains open here.
- **Examples.** [Midpoint](OC22/Midpoint.lean) checks the finite midpoint obstruction and four-site baseline. [Profiles](OC22/Profiles.lean) checks sign weights and their moments. The full operational task, general single-action procedure, common-reference construction and extension to specified sequential identities are outside these formal endpoints.

This repository contains no decision procedure for arbitrary operational theories or general tensor networks.
