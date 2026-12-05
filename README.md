# Weakly Circle-Preserving Maps of Spheres and a Conjecture on Mobius Transformation (MathOverflow 117659)

Self-contained Lean 4 and Mathlib resolution of [MathOverflow question 117659](https://mathoverflow.net/questions/117659) (*A conjecture on Mobius transformation*, posed on December 30, 2012 by woodbass), accompanied by the 27-page AMS LaTeX paper in `paper/mathoverflow_117659.tex` (`paper/mathoverflow_117659.pdf`).

## Main Results

Without assuming continuity, measurability, injectivity, or surjectivity, call a map `f : S^n -> S^N` weakly circle-preserving (`Mathoverflow117659.IsWeaklyCirclePreserving`) if the image of every round circle of `S^n` is contained in some round circle of `S^N`, and say `f` has general-position range (`Mathoverflow117659.HasGeneralPositionRange`) if `f(S^n)` contains `n + 3` distinct points with no `n + 2` contained in any single round `(n - 1)`-sphere of `S^N`.

1. **Arbitrary-codimension classification and MathOverflow 117659.** For all integers `1 < n <= N`, every weakly circle-preserving map `f : S^n -> S^N` with general-position range is a Mobius embedding (`Mathoverflow117659.weakly_circle_preserving_into_sphere`). Setting `N = n` and applying `Mathoverflow117659.isMobiusEmbedding_self_iff` proves that every such self-map `f : S^n -> S^n` is a Mobius transformation (`Mathoverflow117659.mathoverflow_117659`), resolving MathOverflow 117659 affirmatively.
2. **Sphere colorings and inductive two-sphere selection.** Every surjective `k`-coloring of `S^2` (`k >= 5`) admits a four-colored round circle (`Mathoverflow117659.no_five_coloring_twoSphere`); every weakly circle-preserving `f : S^n -> S^N` (`1 < n <= N`) with general-position range admits a round `2`-sphere whose image contains five distinct points with no four concyclic (`Mathoverflow117659.exists_twoSphere_circularGP`); and every surjective `k`-coloring of `S^n` (`n > 1`, `k >= n + 3`) admits an `(n + 2)`-colored round `(n - 1)`-sphere (`Mathoverflow117659.no_sphere_coloring_without_rich_hypersphere`).
3. **Global six-point and five-point theorems on `S^2`.** For every `N >= 2`, any weakly circle-preserving `f : S^2 -> S^N` with `|f(S^2)| >= 6` omitting at least two range points from every round circle is a Mobius embedding (`Mathoverflow117659.weakly_circle_preserving_six_point`), and hence so is any weakly circle-preserving `f : S^2 -> S^N` with five distinct range points, no four concyclic (`Mathoverflow117659.weakly_circle_preserving_twoSphere`).
4. **Weakly hypersphere-preserving rigidity and dual sharpness.** For every `n > 1`, any map `f : S^n -> S^n` sending each round `(n - 1)`-sphere into a round `(n - 1)`-sphere and having general-position range belongs to `Mob(S^n)` (`Mathoverflow117659.weakly_hypersphere_preserving_isMobius`). Both the cardinality threshold `n + 3` and universal `(n + 2)`-point non-cosphericality are sharp for every `n > 1` (`Mathoverflow117659.sharpness_n_plus_two`, `Mathoverflow117659.sharpness_cospherical_subfamily`).

## Repository Layout

- `Mathoverflow117659.lean` (8,019 lines): complete self-contained formalization over two Mathlib imports (`8` public definitions and abbreviations, `11` exported theorems).
- `Challenge.lean` (201 lines), `Solution.lean`, and `comparator.json`: standalone problem interface and comparator specification covering all `11` exported theorems under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `paper/mathoverflow_117659.tex` and `paper/mathoverflow_117659.pdf`: 27-page companion AMS LaTeX paper.
- `formalization.yaml`: structured project and statement-alignment metadata for the [Palomar Registry](https://submit.palomar-registry.org/).

## Verification

```sh
lake exe cache get
lake build
```

All `11` exported theorems compile without `sorry`, `decide`, `native_decide`, heartbeat overrides, or custom axioms, depending only on `propext`, `Classical.choice`, and `Quot.sound`.

## License

Apache License 2.0 (`LICENSE`).
