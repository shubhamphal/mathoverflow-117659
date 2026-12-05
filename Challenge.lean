module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter

@[expose] public section

namespace Mathoverflow117659

/-- The unit sphere `S^n` in Euclidean `(n + 1)`-space. -/
abbrev Sph (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- `C` is a round sphere in `S^n` cut out by an affine subspace of dimension `d`
(`d = 2` gives round circles, `d = 3` gives round `2`-spheres, and `d = n` gives round
`(n - 1)`-spheres). -/
def IsRoundSphere (n d : ℕ) (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
    Module.finrank ℝ P.direction = d ∧
      C = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Sph n ∧ C.Nontrivial

/-- Generators of the full Mobius group of `S^n`: restrictions of linear isometries of
Euclidean `(n + 1)`-space and of inversions in spheres orthogonal to `S^n`. -/
def MobiusGen (n : ℕ) : Set (Function.End (Sph n)) :=
  {g | (∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
          ∀ x : Sph n, ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = A x) ∨
       (∃ c : EuclideanSpace ℝ (Fin (n + 1)), 1 < ‖c‖ ∧
          ∀ x : Sph n, ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) =
            c + ((‖c‖ ^ 2 - 1) / ‖(x : EuclideanSpace ℝ (Fin (n + 1))) - c‖ ^ 2) •
              ((x : EuclideanSpace ℝ (Fin (n + 1))) - c))}

/-- `f` belongs to the full Mobius group of `S^n` (including orientation-reversing maps). -/
def IsMobius (n : ℕ) (f : Sph n → Sph n) : Prop :=
  (f : Function.End (Sph n)) ∈ Submonoid.closure (MobiusGen n)

/-- `f : S^n -> S^N` is weakly circle-preserving: every round circle of `S^n` is mapped into
some round circle of `S^N`. -/
def IsWeaklyCirclePreserving (n N : ℕ) (f : Sph n → Sph N) : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
    ∃ C' : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N 2 C' ∧
      ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
        ((f x : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∈ C'

/-- `f : S^n -> S^n` is weakly hypersphere-preserving: every round `(n - 1)`-sphere of `S^n`
is mapped into some round `(n - 1)`-sphere of `S^n`. -/
def IsWeaklyHyperspherePreserving (n : ℕ) (f : Sph n → Sph n) : Prop :=
  ∀ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T →
    ∃ T' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T' ∧
      ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ T →
        ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T'

/-- The range of `f : S^n -> S^N` contains `n + 3` distinct points of which no `n + 2` lie in
a single round `(n - 1)`-sphere of `S^N`. -/
def HasGeneralPositionRange (n N : ℕ) (f : Sph n → Sph N) : Prop :=
  ∃ p : Fin (n + 3) → Sph N, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
    ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N n T ∧
      ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∈ T

/-- `f : S^n -> S^N` is a Mobius embedding: a linear isometric inclusion of `S^n` into `S^N`
followed by a Mobius transformation of `S^N`. -/
def IsMobiusEmbedding (n N : ℕ) (f : Sph n → Sph N) : Prop :=
  ∃ (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1)))
    (M : Sph N → Sph N),
    IsMobius N M ∧
      ∀ (x : Sph n) (y : Sph N),
        (y : EuclideanSpace ℝ (Fin (N + 1))) = A (x : Sph n) → f x = M y

/-- A Mobius embedding `S^n -> S^n` of equal dimensions is precisely a Mobius transformation of
`S^n`. -/
theorem isMobiusEmbedding_self_iff (n : ℕ) (f : Sph n → Sph n) :
    IsMobiusEmbedding n n f ↔ IsMobius n f := by
  sorry

/-- The five-coloring theorem on `S^2`: for every `k >= 5` and every surjective coloring
`c : S^2 -> Fin k`, there exists a round circle of `S^2` on which `c` attains at least four
distinct colors. -/
theorem no_five_coloring_twoSphere (k : ℕ) (hk : 5 ≤ k) (c : Sph 2 → Fin k)
    (hc : Function.Surjective c) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsRoundSphere 2 2 C ∧
      ∃ s : Finset (Fin k), 4 ≤ s.card ∧
        ∀ i ∈ s, ∃ x : Sph 2, (x : EuclideanSpace ℝ (Fin 3)) ∈ C ∧ c x = i := by
  sorry

/-- Inductive round `2`-sphere selection: for `1 < n <= N`, every weakly circle-preserving map
`f : S^n -> S^N` with general-position range admits a round `2`-sphere `S` in `S^n` whose image
contains five distinct points with no four contained in a single round circle of `S^N`. -/
theorem exists_twoSphere_circularGP (n N : ℕ) (hn : 1 < n) (hN : n ≤ N)
    (f : Sph n → Sph N) (hf : IsWeaklyCirclePreserving n N f)
    (hgp : HasGeneralPositionRange n N f) :
    ∃ S : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 3 S ∧
      ∃ q : Fin 5 → Sph N, Function.Injective q ∧
        (∀ i : Fin 5, ∃ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ S ∧ f x = q i) ∧
        ∀ i : Fin 5, ¬ ∃ C' : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N 2 C' ∧
          ∀ j : Fin 5, j ≠ i → ((q j : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∈ C' := by
  sorry

/-- Higher-dimensional sphere-coloring theorem: for every `n > 1`, every `k >= n + 3`, and every
surjective coloring `c : S^n -> Fin k`, there exists a round `(n - 1)`-sphere of `S^n` on which
`c` attains at least `n + 2` distinct colors. -/
theorem no_sphere_coloring_without_rich_hypersphere (n k : ℕ) (hn : 1 < n) (hk : n + 3 ≤ k)
    (c : Sph n → Fin k) (hc : Function.Surjective c) :
    ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
      ∃ s : Finset (Fin k), n + 2 ≤ s.card ∧
        ∀ i ∈ s, ∃ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ T ∧ c x = i := by
  sorry

/-- Global six-point theorem in arbitrary codimension: for `N >= 2`, every weakly
circle-preserving map `f : S^2 -> S^N` whose range has cardinality at least `6` and omits at
least two distinct points outside every round circle of `S^N` is a Mobius embedding. -/
theorem weakly_circle_preserving_six_point (N : ℕ) (hN : 2 ≤ N) (f : Sph 2 → Sph N)
    (hf : IsWeaklyCirclePreserving 2 N f)
    (h6 : ∃ s : Finset (Sph N), 6 ≤ s.card ∧ (s : Set (Sph N)) ⊆ Set.range f)
    (hmiss : ∀ C' : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N 2 C' →
      ∃ u v : Sph N, u ∈ Set.range f ∧ v ∈ Set.range f ∧ u ≠ v ∧
        ((u : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∉ C' ∧
        ((v : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∉ C') :
    IsMobiusEmbedding 2 N f := by
  sorry

/-- Five-point theorem in arbitrary codimension: for `N >= 2`, every weakly circle-preserving
map `f : S^2 -> S^N` whose range contains five distinct points with no four contained in a
single round circle of `S^N` is a Mobius embedding. -/
theorem weakly_circle_preserving_twoSphere (N : ℕ) (hN : 2 ≤ N) (f : Sph 2 → Sph N)
    (hf : IsWeaklyCirclePreserving 2 N f) (hgp : HasGeneralPositionRange 2 N f) :
    IsMobiusEmbedding 2 N f := by
  sorry

/-- Arbitrary-codimension classification of weakly circle-preserving maps between spheres:
for `1 < n <= N`, every map `f : S^n -> S^N` (with no regularity, injectivity, or surjectivity
hypothesis) carrying every round circle into some round circle and whose range contains `n + 3`
distinct points with no `n + 2` contained in a single round `(n - 1)`-sphere of `S^N` is a
Mobius embedding. -/
theorem weakly_circle_preserving_into_sphere (n N : ℕ) (hn : 1 < n) (hN : n ≤ N)
    (f : Sph n → Sph N) (hf : IsWeaklyCirclePreserving n N f)
    (hgp : HasGeneralPositionRange n N f) :
    IsMobiusEmbedding n N f := by
  sorry

/-- Resolution of MathOverflow question 117659: for every integer `n > 1`, every mapping
`f : S^n -> S^n` that maps every round circle into some round circle and whose range contains
`n + 3` distinct points with no `n + 2` contained in a single round `(n - 1)`-sphere is a
Mobius transformation of `S^n`. -/
theorem mathoverflow_117659 :
    ∀ (n : ℕ), 1 < n → ∀ (f : Sph n → Sph n),
      (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
        ∃ C' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C' ∧
          ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
            ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ C') →
      (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
        ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
          ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) →
      IsMobius n f := by
  sorry

/-- Weakly hypersphere-preserving maps on `S^n` (`n > 1`) under the same `(n + 3)`-point
general-position hypothesis are Mobius transformations. -/
theorem weakly_hypersphere_preserving_isMobius (n : ℕ) (hn : 1 < n) (f : Sph n → Sph n)
    (hf : IsWeaklyHyperspherePreserving n f) (hgp : HasGeneralPositionRange n n f) :
    IsMobius n f := by
  sorry

/-- Sharpness of the range cardinality threshold `n + 3`: for every integer `n > 1`, there exists
a non-Mobius map `f : S^n -> S^n` that is both weakly circle-preserving and weakly
hypersphere-preserving and whose range consists of exactly `n + 2` points not contained in any
single round `(n - 1)`-sphere. -/
theorem sharpness_n_plus_two (n : ℕ) (hn : 1 < n) :
    ∃ f : Sph n → Sph n,
      IsWeaklyCirclePreserving n n f ∧
      IsWeaklyHyperspherePreserving n f ∧
      (∃ p : Fin (n + 2) → Sph n, Function.Injective p ∧
        Set.range f = Set.range p ∧
        ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
          ∀ j : Fin (n + 2), ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) ∧
      ¬ IsMobius n f := by
  sorry

/-- Sharpness of the universal `(n + 2)`-point non-cosphericality condition: for every integer
`n > 1`, there exists a non-Mobius map `f : S^n -> S^n` with infinite range that is both weakly
circle-preserving and weakly hypersphere-preserving, and whose range contains `n + 3` distinct
points among which exactly one `(n + 2)`-element subfamily lies in a round `(n - 1)`-sphere while
all remaining `n + 2` subfamilies of size `n + 2` are in general position. -/
theorem sharpness_cospherical_subfamily (n : ℕ) (hn : 1 < n) :
    ∃ f : Sph n → Sph n,
      IsWeaklyCirclePreserving n n f ∧
      IsWeaklyHyperspherePreserving n f ∧
      (Set.range f).Infinite ∧
      (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
        ∃ i₀ : Fin (n + 3),
          (∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
            ∀ j : Fin (n + 3), j ≠ i₀ →
              ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) ∧
          ∀ i : Fin (n + 3), i ≠ i₀ →
            ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
              ∀ j : Fin (n + 3), j ≠ i →
                ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) ∧
      ¬ IsMobius n f := by
  sorry

end Mathoverflow117659

end
