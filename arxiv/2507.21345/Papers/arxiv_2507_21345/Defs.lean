module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, "Spectral
   properties of distance Laplacian matrices of complex unit gain graphs", arXiv:2507.21345 (v1),
   https://arxiv.org/abs/2507.21345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.SimpleGraph.UnitGain
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Gain Distance Matrices, Compatibility, and Gain Distance Laplacians (`arXiv:2507.21345v1`)

This module formalizes the foundational definitions and basic properties from Section 2 and the
opening of Section 3 of `arXiv:2507.21345v1` (*"Spectral properties of distance Laplacian matrices
of complex unit gain graphs"* by Aniruddha Samanta and Deepshikha):

1. Lexicographic ordering on `ℂ` (`complexLexLE`, `complexLexLT`, `complexLexLinearOrder`), defined
   as a scoped non-instance `LinearOrder ℂ` (explicitly kept out of global typeclass search to avoid
   clashing with `ComplexOrder`), together with real/imaginary-part characterizations matching the
   source paper's maximum-real-then-maximum-imaginary and minimum-real-then-minimum-imaginary rules.
2. Shortest walks (`shortestWalkFinset`) and the extremal shortest-path sets `shortestPathsMaxRe`
   ($\mathcal{P}^{\max}(s,t)$) and `shortestPathsMinRe` ($\mathcal{P}^{\min}(s,t)$).
3. Auxiliary gain functions `auxMaxGain` ($\varphi_{\max}^{<}$) and `auxMinGain`
   ($\varphi_{\min}^{<}$), evaluating to $0 \in \mathbb{C}$ on the diagonal with underlying
   $\mathbb{T}$-valued off-diagonal gains `auxMaxCircle` and `auxMinCircle`, together with gain
   distances `maxGainDist` / `minGainDist`, gain distance matrices `maxGainDistMatrix`
   ($\mathcal{D}_{<}^{\max}(\Phi)$) and `minGainDistMatrix` ($\mathcal{D}_{<}^{\min}(\Phi)$), and
   reverse-ordering duality (`maxGainDistMatrix` / `minGainDistMatrix` under `OrderDual V`).
4. Vertex-ordering independence (`IsOrderingIndependent`) and gain distance compatibility
   (`IsDistanceCompatible`), proved equivalent to invariance under all total orderings and to
   path-independence of shortest-walk gains, along with associated complete unit gain graphs
   `maxCompleteUnitGain` ($K^{\mathcal{D}^{\max}_{<}}(\Phi)$) and `minCompleteUnitGain`
   ($K^{\mathcal{D}^{\min}_{<}}(\Phi)$) and pullback compatibility.
5. Gain distance Laplacian and signless Laplacian matrices (`gainDistLapMax`, `gainDistLapMin`,
   `gainDistSignlessLapMax`, `gainDistSignlessLapMin`), their identification with positively
   weighted complete-graph unit-gain Laplacians (`gainDistLapMax_eq_weightedLapMatrix`),
   Hermiticity, positive semidefiniteness, and entrywise modulus comparison
   `‖gainDistLapMax φ i j‖ = G.distSignlessLapMatrix ℝ i j`.

## Main declarations

* `Papers.arxiv_2507_21345.complexLexLE`, `Papers.arxiv_2507_21345.complexLexLT`,
  `Papers.arxiv_2507_21345.complexLexLinearOrder`.
* `Papers.arxiv_2507_21345.shortestWalkFinset`, `Papers.arxiv_2507_21345.shortestPathsMaxRe`,
  `Papers.arxiv_2507_21345.shortestPathsMinRe`.
* `Papers.arxiv_2507_21345.auxMaxGain`, `Papers.arxiv_2507_21345.auxMinGain`,
  `Papers.arxiv_2507_21345.auxMaxGain_symm`, `Papers.arxiv_2507_21345.auxMinGain_symm`,
  `Papers.arxiv_2507_21345.maxGainDistMatrix`, `Papers.arxiv_2507_21345.minGainDistMatrix`.
* `Papers.arxiv_2507_21345.IsOrderingIndependent`,
  `Papers.arxiv_2507_21345.IsDistanceCompatible`,
  `Papers.arxiv_2507_21345.isDistanceCompatible_iff_shortest_walk_gain_eq`,
  `Papers.arxiv_2507_21345.isDistanceCompatible_iff_forall_linearOrder`,
  `Papers.arxiv_2507_21345.IsDistanceCompatible.isOrderingIndependent`.
* `Papers.arxiv_2507_21345.maxCompleteUnitGain`,
  `Papers.arxiv_2507_21345.minCompleteUnitGain`,
  `Papers.arxiv_2507_21345.pullback_maxCompleteUnitGain_eq`,
  `Papers.arxiv_2507_21345.pullback_minCompleteUnitGain_eq`.
* `Papers.arxiv_2507_21345.gainDistLapMax`, `Papers.arxiv_2507_21345.gainDistLapMin`,
  `Papers.arxiv_2507_21345.gainDistSignlessLapMax`,
  `Papers.arxiv_2507_21345.gainDistSignlessLapMin`,
  `Papers.arxiv_2507_21345.gainDistLapMax_eq_weightedLapMatrix`,
  `Papers.arxiv_2507_21345.gainDistLapMin_eq_weightedLapMatrix`,
  `Papers.arxiv_2507_21345.norm_gainDistLapMax_eq_distSignlessLapMatrix`.

## Source correspondence

Corresponds to `Gain_Distance_Laplacian__21-06-2022_.tex`
(`arXiv:2507.21345v1`, Sections 2 and 3, lines 55–163).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2507_21345

/-! ### 1. Lexicographic Order on `ℂ` -/

section ComplexLex

/-- Lexicographic comparison on `ℂ`: `z ≤_lex w` iff `z.re < w.re`, or `z.re = w.re ∧ z.im ≤ w.im`.
-/
def complexLexLE (z w : ℂ) : Prop :=
  z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)

/-- Strict lexicographic comparison on `ℂ`: `z <_lex w` iff `z.re < w.re`, or
`z.re = w.re ∧ z.im < w.im`. -/
def complexLexLT (z w : ℂ) : Prop :=
  z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)

theorem complexLexLE_def (z w : ℂ) :
    complexLexLE z w = (z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)) := rfl

theorem complexLexLT_def (z w : ℂ) :
    complexLexLT z w = (z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)) := rfl

@[simp, grind =]
theorem complexLexLE_iff (z w : ℂ) :
    complexLexLE z w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im) := Iff.rfl

@[simp, grind =]
theorem complexLexLT_iff (z w : ℂ) :
    complexLexLT z w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im) := Iff.rfl

theorem complexLexLE_refl (z : ℂ) : complexLexLE z z :=
  Or.inr ⟨rfl, le_rfl⟩

theorem complexLexLE_trans {x y z : ℂ} (hxy : complexLexLE x y) (hyz : complexLexLE y z) :
    complexLexLE x z := by
  rcases hxy with h1 | ⟨h1re, h1im⟩
  · rcases hyz with h2 | ⟨h2re, _⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2re ▸ h1)
  · rcases hyz with h2 | ⟨h2re, h2im⟩
    · exact Or.inl (h1re.symm ▸ h2)
    · exact Or.inr ⟨h1re.trans h2re, h1im.trans h2im⟩

theorem complexLexLE_antisymm {x y : ℂ} (hxy : complexLexLE x y) (hyx : complexLexLE y x) :
    x = y := by
  rcases hxy with h1 | ⟨h1re, h1im⟩ <;> rcases hyx with h2 | ⟨h2re, h2im⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd (h2re ▸ h1) (lt_irrefl _)
  · exact absurd (h1re ▸ h2) (lt_irrefl _)
  · exact Complex.ext h1re (le_antisymm h1im h2im)

theorem complexLexLE_total (x y : ℂ) : complexLexLE x y ∨ complexLexLE y x := by
  rcases lt_trichotomy x.re y.re with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total x.im y.im with him | him
    · exact Or.inl (Or.inr ⟨heq, him⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, him⟩)
  · exact Or.inr (Or.inl hgt)

theorem complexLexLT_iff_le_not_ge (x y : ℂ) :
    complexLexLT x y ↔ complexLexLE x y ∧ ¬ complexLexLE y x := by
  constructor
  · rintro (hlt | ⟨hre, him⟩)
    · refine ⟨Or.inl hlt, fun hyx ↦ ?_⟩
      rcases hyx with hyx | ⟨hre, _⟩
      · exact absurd (hlt.trans hyx) (lt_irrefl _)
      · exact absurd (hre ▸ hlt) (lt_irrefl _)
    · refine ⟨Or.inr ⟨hre, him.le⟩, fun hyx ↦ ?_⟩
      rcases hyx with hyx | ⟨_, hyim⟩
      · exact absurd (hre ▸ hyx) (lt_irrefl _)
      · exact absurd him hyim.not_gt
  · rintro ⟨hxy, nhyx⟩
    rcases hxy with hlt | ⟨hre, him⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hre, lt_of_le_of_ne him fun him_eq ↦ nhyx ?_⟩
      exact Or.inr ⟨hre.symm, him_eq.ge⟩

/-- Explicit lexicographic `LinearOrder` on `ℂ` (kept as a `def` so it is never registered as a
global `LinearOrder ℂ` instance). -/
@[instance_reducible] noncomputable def complexLexLinearOrder : LinearOrder ℂ where
  le := complexLexLE
  lt := complexLexLT
  le_refl := complexLexLE_refl
  le_trans _ _ _ := complexLexLE_trans
  le_antisymm _ _ := complexLexLE_antisymm
  le_total := complexLexLE_total
  lt_iff_le_not_ge := complexLexLT_iff_le_not_ge
  toDecidableLE := Classical.decRel _

/-- Reversing `z` and `w` reverses lexicographic comparison on their conjugates:
`star z ≤_lex star w` iff `z.re < w.re ∨ (z.re = w.re ∧ w.im ≤ z.im)`. -/
theorem complexLexLE_conj_iff (z w : ℂ) :
    complexLexLE (starRingEnd ℂ z) (starRingEnd ℂ w) ↔
      z.re < w.re ∨ (z.re = w.re ∧ w.im ≤ z.im) := by
  simp [complexLexLE]

/-- Conjugation flips maximum vs minimum real/imaginary selection:
`w ≤_lex z` in lexicographic order implies `star z` is minimal in real part whenever `z` is
maximal in real part, and vice versa when flipped on imaginary parts. -/
theorem complexLexLE_conj_swap_iff (z w : ℂ) :
    complexLexLE (starRingEnd ℂ z) (starRingEnd ℂ w) ↔
      z.re < w.re ∨ (z.re = w.re ∧ w.im ≤ z.im) :=
  complexLexLE_conj_iff z w

/-- Over a nonempty `Finset` of complex numbers, the maximum element under `complexLexLinearOrder`
achieves the maximum real part and, among elements achieving that real part, the maximum imaginary
part. -/
theorem complexLex_max'_spec {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℂ) :
    let _ := complexLexLinearOrder
    let m : ℂ := (s.image f).max' (hs.image f)
    m ∈ s.image f ∧ (∀ a ∈ s, (f a).re ≤ m.re) ∧
      (∀ a ∈ s, (f a).re = m.re → (f a).im ≤ m.im) := by
  let _ := complexLexLinearOrder
  set m : ℂ := @Finset.max' ℂ complexLexLinearOrder (s.image f) (hs.image f)
  have hm_mem : m ∈ s.image f :=
    @Finset.max'_mem ℂ complexLexLinearOrder (s.image f) (hs.image f)
  refine ⟨hm_mem, fun a ha ↦ ?_, fun a ha hre ↦ ?_⟩
  · have hle : complexLexLE (f a) m :=
      @Finset.le_max' ℂ complexLexLinearOrder (s.image f) (f a) (Finset.mem_image_of_mem f ha)
    rcases (complexLexLE_iff (f a) m).mp hle with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  · have hle : complexLexLE (f a) m :=
      @Finset.le_max' ℂ complexLexLinearOrder (s.image f) (f a) (Finset.mem_image_of_mem f ha)
    rcases (complexLexLE_iff (f a) m).mp hle with hlt | ⟨_, him⟩
    · exact absurd hre hlt.ne
    · exact him

/-- Over a nonempty `Finset` of complex numbers, the minimum element under `complexLexLinearOrder`
achieves the minimum real part and, among elements achieving that real part, the minimum imaginary
part. -/
theorem complexLex_min'_spec {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℂ) :
    let _ := complexLexLinearOrder
    let m : ℂ := (s.image f).min' (hs.image f)
    m ∈ s.image f ∧ (∀ a ∈ s, m.re ≤ (f a).re) ∧
      (∀ a ∈ s, (f a).re = m.re → m.im ≤ (f a).im) := by
  let _ := complexLexLinearOrder
  set m : ℂ := @Finset.min' ℂ complexLexLinearOrder (s.image f) (hs.image f)
  have hm_mem : m ∈ s.image f :=
    @Finset.min'_mem ℂ complexLexLinearOrder (s.image f) (hs.image f)
  refine ⟨hm_mem, fun a ha ↦ ?_, fun a ha hre ↦ ?_⟩
  · have hle : complexLexLE m (f a) :=
      @Finset.min'_le ℂ complexLexLinearOrder (s.image f) (f a) (Finset.mem_image_of_mem f ha)
    rcases (complexLexLE_iff m (f a)).mp hle with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  · have hle : complexLexLE m (f a) :=
      @Finset.min'_le ℂ complexLexLinearOrder (s.image f) (f a) (Finset.mem_image_of_mem f ha)
    rcases (complexLexLE_iff m (f a)).mp hle with hlt | ⟨_, him⟩
    · exact absurd hre.symm hlt.ne
    · exact him

/-- The lexicographic maximum of `{star z | z ∈ f '' s}` equals the conjugate of the value in
`f '' s` maximizing `re` and minimizing `im` (equivalently, `m = max_lex (conj ∘ f)` iff
`star m` has maximum `re` among `f '' s` and minimum `im` among elements of `f '' s` with that
maximum `re`). -/
theorem complexLex_max'_conj_eq {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℂ) :
    let _ := complexLexLinearOrder
    let m : ℂ := (s.image (fun a ↦ starRingEnd ℂ (f a))).max' (hs.image _)
    (∀ a ∈ s, (f a).re ≤ (starRingEnd ℂ m).re) ∧
      (∀ a ∈ s, (f a).re = (starRingEnd ℂ m).re → (starRingEnd ℂ m).im ≤ (f a).im) := by
  let _ := complexLexLinearOrder
  set m : ℂ := @Finset.max' ℂ complexLexLinearOrder
    (s.image (fun a ↦ starRingEnd ℂ (f a))) (hs.image _)
  have hspec := complexLex_max'_spec s hs (fun a ↦ starRingEnd ℂ (f a))
  dsimp only at hspec
  refine ⟨fun a ha ↦ ?_, fun a ha hre ↦ ?_⟩
  · have h := hspec.2.1 a ha
    simpa [Complex.conj_re] using h
  · have h := hspec.2.2 a ha (by simpa [Complex.conj_re] using hre)
    simp only [Complex.conj_im] at h ⊢
    linarith

/-- Symmetric conjugation duality for `min'`. -/
theorem complexLex_min'_conj_eq {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℂ) :
    let _ := complexLexLinearOrder
    let m : ℂ := (s.image (fun a ↦ starRingEnd ℂ (f a))).min' (hs.image _)
    (∀ a ∈ s, (starRingEnd ℂ m).re ≤ (f a).re) ∧
      (∀ a ∈ s, (f a).re = (starRingEnd ℂ m).re → (f a).im ≤ (starRingEnd ℂ m).im) := by
  let _ := complexLexLinearOrder
  set m : ℂ := (s.image (fun a ↦ starRingEnd ℂ (f a))).min' (hs.image _)
  have hspec := complexLex_min'_spec s hs (fun a ↦ starRingEnd ℂ (f a))
  dsimp only at hspec
  refine ⟨fun a ha ↦ ?_, fun a ha hre ↦ ?_⟩
  · have h := hspec.2.1 a ha
    simpa [Complex.conj_re] using h
  · have h := hspec.2.2 a ha (by simpa [Complex.conj_re] using hre)
    simp only [Complex.conj_im] at h ⊢
    linarith

end ComplexLex

/-! ### 2. Shortest Walks and Extremal Real-Part Sets -/

section ShortestPaths

variable {V : Type*} [Finite V]

/-- The finite set of all shortest walks (equivalently shortest paths) from `s` to `t` in `G`:
`{p : G.Walk s t | p.length = G.dist s t}`. -/
noncomputable def shortestWalkFinset (G : SimpleGraph V) (s t : V) : Finset (G.Walk s t) :=
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq V
  let _ : G.LocallyFinite :=
    fun v ↦ @Subtype.fintype V (· ∈ G.neighborSet v) (Classical.decPred _) _
  G.finsetWalkLength (G.dist s t) s t

theorem shortestWalkFinset_def (G : SimpleGraph V) (s t : V) :
    shortestWalkFinset G s t =
      (let _ := Fintype.ofFinite V
       let _ := Classical.decEq V
       let _ : G.LocallyFinite :=
         fun v ↦ @Subtype.fintype V (· ∈ G.neighborSet v) (Classical.decPred _) _
       G.finsetWalkLength (G.dist s t) s t) := rfl

@[simp, grind =]
theorem mem_shortestWalkFinset_iff (G : SimpleGraph V) {s t : V} (p : G.Walk s t) :
    p ∈ shortestWalkFinset G s t ↔ p.length = G.dist s t := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq V
  let _ : G.LocallyFinite :=
    fun v ↦ @Subtype.fintype V (· ∈ G.neighborSet v) (Classical.decPred _) _
  exact G.mem_finsetWalkLength_iff

theorem isPath_of_mem_shortestWalkFinset {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    (hp : p ∈ shortestWalkFinset G s t) : p.IsPath :=
  p.isPath_of_length_eq_dist ((mem_shortestWalkFinset_iff G p).mp hp)

theorem shortestWalkFinset_nonempty_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (s t : V) : (shortestWalkFinset G s t).Nonempty := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s t
  exact ⟨p, (mem_shortestWalkFinset_iff G p).mpr hp⟩

/-- Reversing walks maps `shortestWalkFinset G s t` to `shortestWalkFinset G t s`. -/
theorem reverse_mem_shortestWalkFinset_iff {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    p.reverse ∈ shortestWalkFinset G t s ↔ p ∈ shortestWalkFinset G s t := by
  rw [mem_shortestWalkFinset_iff, mem_shortestWalkFinset_iff, SimpleGraph.Walk.length_reverse,
    G.dist_comm]

/-- The set `\mathcal{P}^{\max}(s, t)` of shortest paths from `s` to `t` maximizing `Re(p.gain φ)`.
-/
noncomputable def shortestPathsMaxRe {G : SimpleGraph V} (φ : G.UnitGain) (s t : V) :
    Set (G.Walk s t) :=
  {p | p ∈ shortestWalkFinset G s t ∧
    ∀ q ∈ shortestWalkFinset G s t, (q.gain φ : ℂ).re ≤ (p.gain φ : ℂ).re}

/-- The set `\mathcal{P}^{\min}(s, t)` of shortest paths from `s` to `t` minimizing `Re(p.gain φ)`.
-/
noncomputable def shortestPathsMinRe {G : SimpleGraph V} (φ : G.UnitGain) (s t : V) :
    Set (G.Walk s t) :=
  {p | p ∈ shortestWalkFinset G s t ∧
    ∀ q ∈ shortestWalkFinset G s t, (p.gain φ : ℂ).re ≤ (q.gain φ : ℂ).re}

theorem mem_shortestPathsMaxRe_iff {G : SimpleGraph V} (φ : G.UnitGain) {s t : V}
    (p : G.Walk s t) :
    p ∈ shortestPathsMaxRe φ s t ↔
      p ∈ shortestWalkFinset G s t ∧
        ∀ q ∈ shortestWalkFinset G s t, (q.gain φ : ℂ).re ≤ (p.gain φ : ℂ).re :=
  Iff.rfl

theorem mem_shortestPathsMinRe_iff {G : SimpleGraph V} (φ : G.UnitGain) {s t : V}
    (p : G.Walk s t) :
    p ∈ shortestPathsMinRe φ s t ↔
      p ∈ shortestWalkFinset G s t ∧
        ∀ q ∈ shortestWalkFinset G s t, (p.gain φ : ℂ).re ≤ (q.gain φ : ℂ).re :=
  Iff.rfl

theorem shortestPathsMaxRe_nonempty {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain)
    (s t : V) : (shortestPathsMaxRe φ s t).Nonempty := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (shortestWalkFinset G s t)
    (fun q ↦ (q.gain φ : ℂ).re) (shortestWalkFinset_nonempty_of_connected hG s t)
  exact ⟨p, hp, hmax⟩

theorem shortestPathsMinRe_nonempty {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain)
    (s t : V) : (shortestPathsMinRe φ s t).Nonempty := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (shortestWalkFinset G s t)
    (fun q ↦ (q.gain φ : ℂ).re) (shortestWalkFinset_nonempty_of_connected hG s t)
  exact ⟨p, hp, hmin⟩

end ShortestPaths

/-! ### 3. Auxiliary Gain Functions and Gain Distance Matrices -/

section AuxGains

private noncomputable def auxMaxCircleOfLt {V : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : Circle :=
  let _ := complexLexLinearOrder
  if hs : (shortestWalkFinset G s t).Nonempty then
    ⟨((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).max' (hs.image _), by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
        (Finset.max'_mem ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ)))
          (hs.image _))
      rw [← hp]
      exact (p.gain φ).2⟩
  else 1

private noncomputable def auxMinCircleOfLt {V : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : Circle :=
  let _ := complexLexLinearOrder
  if hs : (shortestWalkFinset G s t).Nonempty then
    ⟨((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).min' (hs.image _), by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ)))
          (hs.image _))
      rw [← hp]
      exact (p.gain φ).2⟩
  else 1

private lemma coe_auxMaxCircleOfLt {V : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (hs : (shortestWalkFinset G s t).Nonempty) :
    (auxMaxCircleOfLt φ s t : ℂ) =
      let _ := complexLexLinearOrder
      ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).max' (hs.image _) := by
  let _ := complexLexLinearOrder
  have h1 : auxMaxCircleOfLt φ s t =
      ⟨((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).max' (hs.image _), by
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
          (Finset.max'_mem ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ)))
            (hs.image _))
        rw [← hp]; exact (p.gain φ).2⟩ := by
    dsimp only [auxMaxCircleOfLt]
    exact dite_eq_left hs
  exact congrArg (fun c : Circle ↦ (c : ℂ)) h1

private lemma coe_auxMinCircleOfLt {V : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (hs : (shortestWalkFinset G s t).Nonempty) :
    (auxMinCircleOfLt φ s t : ℂ) =
      let _ := complexLexLinearOrder
      ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).min' (hs.image _) := by
  let _ := complexLexLinearOrder
  have h1 : auxMinCircleOfLt φ s t =
      ⟨((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).min' (hs.image _), by
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
          (Finset.min'_mem ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ)))
            (hs.image _))
        rw [← hp]; exact (p.gain φ).2⟩ := by
    dsimp only [auxMinCircleOfLt]
    exact dite_eq_left hs
  exact congrArg (fun c : Circle ↦ (c : ℂ)) h1

/-- Raw circle-valued maximum shortest-path gain from `s` to `t` with respect to `<`
(used directly for the matrix entry when `s ≠ t` and for the complete unit gain graph):
for `s < t`, picks `max_lex {p.gain φ | p ∈ shortestWalkFinset G s t}`; for `t < s`, picks the
conjugate/inverse of the `t → s` value; for `s = t`, evaluates to `1`. -/
noncomputable def auxMaxCircle {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : Circle :=
  if _ : s < t then
    let _ := complexLexLinearOrder
    if hs : (shortestWalkFinset G s t).Nonempty then
      ⟨((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).max' (hs.image _), by
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
          (Finset.max'_mem ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ)))
            (hs.image _))
        rw [← hp]
        exact (p.gain φ).2⟩
    else 1
  else if _ : t < s then
    (let _ := complexLexLinearOrder
     if hs : (shortestWalkFinset G t s).Nonempty then
       ⟨((shortestWalkFinset G t s).image (fun p ↦ (p.gain φ : ℂ))).max' (hs.image _), by
         obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
           (Finset.max'_mem ((shortestWalkFinset G t s).image (fun p ↦ (p.gain φ : ℂ)))
             (hs.image _))
         rw [← hp]
         exact (p.gain φ).2⟩
     else 1)⁻¹
  else 1

/-- Raw circle-valued minimum shortest-path gain from `s` to `t` with respect to `<`:
for `s < t`, picks `min_lex {p.gain φ | p ∈ shortestWalkFinset G s t}`; for `t < s`, picks the
conjugate/inverse of the `t → s` value; for `s = t`, evaluates to `1`. -/
noncomputable def auxMinCircle {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : Circle :=
  if _ : s < t then
    let _ := complexLexLinearOrder
    if hs : (shortestWalkFinset G s t).Nonempty then
      ⟨((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).min' (hs.image _), by
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
          (Finset.min'_mem ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ)))
            (hs.image _))
        rw [← hp]
        exact (p.gain φ).2⟩
    else 1
  else if _ : t < s then
    (let _ := complexLexLinearOrder
     if hs : (shortestWalkFinset G t s).Nonempty then
       ⟨((shortestWalkFinset G t s).image (fun p ↦ (p.gain φ : ℂ))).min' (hs.image _), by
         obtain ⟨p, _, hp⟩ := Finset.mem_image.mp
           (Finset.min'_mem ((shortestWalkFinset G t s).image (fun p ↦ (p.gain φ : ℂ)))
             (hs.image _))
         rw [← hp]
         exact (p.gain φ).2⟩
     else 1)⁻¹
  else 1

private lemma auxMaxCircle_eq_ite {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) :
    auxMaxCircle φ s t =
      if _ : s < t then auxMaxCircleOfLt φ s t
      else if _ : t < s then (auxMaxCircleOfLt φ t s)⁻¹
      else 1 := rfl

private lemma auxMinCircle_eq_ite {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) :
    auxMinCircle φ s t =
      if _ : s < t then auxMinCircleOfLt φ s t
      else if _ : t < s then (auxMinCircleOfLt φ t s)⁻¹
      else 1 := rfl

/-- Complex maximum auxiliary gain function $\varphi_{\max}^{<}(s, t)$: equals `0` on the diagonal
`s = t` and `(auxMaxCircle φ s t : ℂ)` for `s ≠ t`. -/
noncomputable def auxMaxGain {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : ℂ :=
  if s = t then 0 else (auxMaxCircle φ s t : ℂ)

/-- Complex minimum auxiliary gain function $\varphi_{\min}^{<}(s, t)$: equals `0` on the diagonal
`s = t` and `(auxMinCircle φ s t : ℂ)` for `s ≠ t`. -/
noncomputable def auxMinGain {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : ℂ :=
  if s = t then 0 else (auxMinCircle φ s t : ℂ)

@[simp]
theorem auxMaxCircle_self {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s : V) : auxMaxCircle φ s s = 1 := by
  rw [auxMaxCircle_eq_ite, dite_eq_right (lt_irrefl s), dite_eq_right (lt_irrefl s)]

@[simp]
theorem auxMinCircle_self {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s : V) : auxMinCircle φ s s = 1 := by
  rw [auxMinCircle_eq_ite, dite_eq_right (lt_irrefl s), dite_eq_right (lt_irrefl s)]

theorem auxMaxCircle_symm {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : auxMaxCircle φ t s = (auxMaxCircle φ s t)⁻¹ := by
  rw [auxMaxCircle_eq_ite, auxMaxCircle_eq_ite]
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hnt : ¬ t < s := hst.not_gt
    rw [dite_eq_right hnt, dite_eq_left hst, dite_eq_left hst]
  · simp
  · have hns : ¬ s < t := hts.not_gt
    rw [dite_eq_left hts, dite_eq_right hns, dite_eq_left hts, inv_inv]

theorem auxMinCircle_symm {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : auxMinCircle φ t s = (auxMinCircle φ s t)⁻¹ := by
  rw [auxMinCircle_eq_ite, auxMinCircle_eq_ite]
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hnt : ¬ t < s := hst.not_gt
    rw [dite_eq_right hnt, dite_eq_left hst, dite_eq_left hst]
  · simp
  · have hns : ¬ s < t := hts.not_gt
    rw [dite_eq_left hts, dite_eq_right hns, dite_eq_left hts, inv_inv]

private lemma coe_auxMaxCircle_of_lt {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (φ : G.UnitGain) {s t : V} (hst : s < t)
    (hs : (shortestWalkFinset G s t).Nonempty) :
    (auxMaxCircle φ s t : ℂ) =
      let _ := complexLexLinearOrder
      ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).max' (hs.image _) := by
  have h1 : auxMaxCircle φ s t = auxMaxCircleOfLt φ s t := by
    rw [auxMaxCircle_eq_ite, dite_eq_left hst]
  rw [h1, coe_auxMaxCircleOfLt φ hs]

private lemma coe_auxMinCircle_of_lt {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (φ : G.UnitGain) {s t : V} (hst : s < t)
    (hs : (shortestWalkFinset G s t).Nonempty) :
    (auxMinCircle φ s t : ℂ) =
      let _ := complexLexLinearOrder
      ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))).min' (hs.image _) := by
  have h1 : auxMinCircle φ s t = auxMinCircleOfLt φ s t := by
    rw [auxMinCircle_eq_ite, dite_eq_left hst]
  rw [h1, coe_auxMinCircleOfLt φ hs]

@[simp]
theorem auxMaxGain_self {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s : V) : auxMaxGain φ s s = 0 := by
  simp [auxMaxGain]

@[simp]
theorem auxMinGain_self {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s : V) : auxMinGain φ s s = 0 := by
  simp [auxMinGain]

theorem auxMaxGain_of_ne {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (hst : s ≠ t) : auxMaxGain φ s t = (auxMaxCircle φ s t : ℂ) := by
  simp [auxMaxGain, hst]

theorem auxMinGain_of_ne {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (hst : s ≠ t) : auxMinGain φ s t = (auxMinCircle φ s t : ℂ) := by
  simp [auxMinGain, hst]

theorem auxMaxGain_symm {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : auxMaxGain φ t s = starRingEnd ℂ (auxMaxGain φ s t) := by
  by_cases h : s = t
  · subst h; simp
  · rw [auxMaxGain_of_ne φ (Ne.symm h), auxMaxGain_of_ne φ h, auxMaxCircle_symm,
      Circle.coe_inv_eq_conj]

theorem auxMinGain_symm {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : auxMinGain φ t s = starRingEnd ℂ (auxMinGain φ s t) := by
  by_cases h : s = t
  · subst h; simp
  · rw [auxMinGain_of_ne φ (Ne.symm h), auxMinGain_of_ne φ h, auxMinCircle_symm,
      Circle.coe_inv_eq_conj]

theorem norm_auxMaxGain_of_ne {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (hst : s ≠ t) : ‖auxMaxGain φ s t‖ = 1 := by
  rw [auxMaxGain_of_ne φ hst, Circle.norm_coe]

theorem norm_auxMinGain_of_ne {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (hst : s ≠ t) : ‖auxMinGain φ s t‖ = 1 := by
  rw [auxMinGain_of_ne φ hst, Circle.norm_coe]

/-- Characterization of `auxMaxCircle φ s t` for `s < t` as the shortest-path gain in
`shortestPathsMaxRe φ s t` with maximal imaginary part. -/
theorem auxMaxCircle_spec_of_lt {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) {s t : V} (hst : s < t) :
    ∃ p ∈ shortestPathsMaxRe φ s t,
      p.gain φ = auxMaxCircle φ s t ∧
      (∀ q ∈ shortestPathsMaxRe φ s t, (q.gain φ : ℂ).im ≤ (auxMaxCircle φ s t : ℂ).im) := by
  let _ := complexLexLinearOrder
  have hs : (shortestWalkFinset G s t).Nonempty :=
    shortestWalkFinset_nonempty_of_connected hG s t
  have hval := coe_auxMaxCircle_of_lt φ hst hs
  have hspec := complexLex_max'_spec (shortestWalkFinset G s t) hs (fun p ↦ (p.gain φ : ℂ))
  dsimp only at hspec
  rw [← hval] at hspec
  obtain ⟨p, hp, hpg⟩ := Finset.mem_image.mp hspec.1
  refine ⟨p, ⟨hp, fun q hq ↦ hpg.symm ▸ hspec.2.1 q hq⟩, Circle.coe_inj.mp hpg, ?_⟩
  intro q ⟨hq, hqmax⟩
  refine hspec.2.2 q hq (le_antisymm (hspec.2.1 q hq) ?_)
  obtain ⟨r, hr, hrg⟩ := Finset.mem_image.mp hspec.1
  rw [← hrg]
  exact hqmax r hr

/-- Characterization of `auxMinCircle φ s t` for `s < t` as the shortest-path gain in
`shortestPathsMinRe φ s t` with minimal imaginary part. -/
theorem auxMinCircle_spec_of_lt {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) {s t : V} (hst : s < t) :
    ∃ p ∈ shortestPathsMinRe φ s t,
      p.gain φ = auxMinCircle φ s t ∧
      (∀ q ∈ shortestPathsMinRe φ s t, (auxMinCircle φ s t : ℂ).im ≤ (q.gain φ : ℂ).im) := by
  let _ := complexLexLinearOrder
  have hs : (shortestWalkFinset G s t).Nonempty :=
    shortestWalkFinset_nonempty_of_connected hG s t
  have hval := coe_auxMinCircle_of_lt φ hst hs
  have hspec := complexLex_min'_spec (shortestWalkFinset G s t) hs (fun p ↦ (p.gain φ : ℂ))
  dsimp only at hspec
  rw [← hval] at hspec
  obtain ⟨p, hp, hpg⟩ := Finset.mem_image.mp hspec.1
  refine ⟨p, ⟨hp, fun q hq ↦ hpg.symm ▸ hspec.2.1 q hq⟩, Circle.coe_inj.mp hpg, ?_⟩
  intro q ⟨hq, hqmin⟩
  refine hspec.2.2 q hq (le_antisymm ?_ (hspec.2.1 q hq))
  obtain ⟨r, hr, hrg⟩ := Finset.mem_image.mp hspec.1
  rw [← hrg]
  exact hqmin r hr

/-- The reverse vertex ordering `<_r` on `V` (`u <_r v ↔ v < u`), induced via
`OrderDual.instLinearOrder V` without altering the underlying type `V`. -/
@[instance_reducible] def reverseLinearOrder (V : Type*) [LinearOrder V] : LinearOrder V :=
  OrderDual.instLinearOrder V

/-- Reverse-ordering formula for `auxMaxCircle` when `s < t`: evaluating under
`reverseLinearOrder V` picks the shortest-path gain maximizing real part and minimizing
imaginary part. -/
theorem auxMaxCircle_dual_eq {V : Type*} [Finite V] [lo : LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) {s t : V} (hst : s < t) :
    ∃ p ∈ shortestPathsMaxRe φ s t,
      p.gain φ = @auxMaxCircle V _ (reverseLinearOrder V) G φ s t ∧
      ∀ q ∈ shortestPathsMaxRe φ s t,
        (@auxMaxCircle V _ (reverseLinearOrder V) G φ s t : ℂ).im ≤ (q.gain φ : ℂ).im := by
  let _ := complexLexLinearOrder
  have hts_dual : @LT.lt V (reverseLinearOrder V).toLT t s := hst
  have ht : (shortestWalkFinset G t s).Nonempty :=
    shortestWalkFinset_nonempty_of_connected hG t s
  have hs_ne : (shortestWalkFinset G s t).Nonempty :=
    shortestWalkFinset_nonempty_of_connected hG s t
  have hsymm : @auxMaxCircle V _ (reverseLinearOrder V) G φ s t =
      (@auxMaxCircle V _ (reverseLinearOrder V) G φ t s)⁻¹ :=
    @auxMaxCircle_symm V _ (reverseLinearOrder V) G φ t s
  have hcircle_ts :=
    @coe_auxMaxCircle_of_lt V _ (reverseLinearOrder V) G φ t s hts_dual ht
  have himage :
      ((shortestWalkFinset G t s).image (fun q ↦ (q.gain φ : ℂ))) =
        (shortestWalkFinset G s t).image (fun p ↦ starRingEnd ℂ (p.gain φ : ℂ)) := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.reverse, (reverse_mem_shortestWalkFinset_iff q).mpr hq, ?_⟩
      rw [SimpleGraph.Walk.gain_reverse, Circle.coe_inv_eq_conj, Complex.conj_conj]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.reverse, (reverse_mem_shortestWalkFinset_iff p).mpr hp, ?_⟩
      rw [SimpleGraph.Walk.gain_reverse, Circle.coe_inv_eq_conj]
  set m : ℂ := @Finset.max' ℂ complexLexLinearOrder
    ((shortestWalkFinset G s t).image (fun p ↦ starRingEnd ℂ (p.gain φ : ℂ))) (hs_ne.image _)
  have hm_eq :
      @Finset.max' ℂ complexLexLinearOrder
        ((shortestWalkFinset G t s).image (fun q ↦ (q.gain φ : ℂ))) (ht.image _) = m := by
    refine @le_antisymm ℂ complexLexLinearOrder.toPartialOrder _ _ ?_ ?_
    · refine @Finset.max'_le ℂ complexLexLinearOrder _ _ _ fun z hz ↦ ?_
      rw [himage] at hz
      exact @Finset.le_max' ℂ complexLexLinearOrder _ z hz
    · refine @Finset.max'_le ℂ complexLexLinearOrder _ _ _ fun z hz ↦ ?_
      rw [← himage] at hz
      exact @Finset.le_max' ℂ complexLexLinearOrder _ z hz
  have hcircle' :
      ((@auxMaxCircle V _ (reverseLinearOrder V) G φ s t : Circle) : ℂ) =
        starRingEnd ℂ m := by
    rw [hsymm, Circle.coe_inv_eq_conj, hcircle_ts]
    exact congrArg (starRingEnd ℂ) hm_eq
  have hspec := complexLex_max'_conj_eq (shortestWalkFinset G s t) hs_ne (fun p ↦ (p.gain φ : ℂ))
  dsimp only at hspec
  have hspec1 : ∀ q ∈ shortestWalkFinset G s t, (q.gain φ : ℂ).re ≤ (starRingEnd ℂ m).re :=
    hspec.1
  have hspec2 : ∀ q ∈ shortestWalkFinset G s t,
      (q.gain φ : ℂ).re = (starRingEnd ℂ m).re → (starRingEnd ℂ m).im ≤ (q.gain φ : ℂ).im :=
    hspec.2
  have hm_mem : m ∈ (shortestWalkFinset G s t).image (fun p ↦ starRingEnd ℂ (p.gain φ : ℂ)) :=
    @Finset.max'_mem ℂ complexLexLinearOrder _ (hs_ne.image _)
  obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hm_mem
  have hp_eq : (p.gain φ : ℂ) =
      (@auxMaxCircle V _ (reverseLinearOrder V) G φ s t : ℂ) := by
    rw [hcircle', ← hpm, Complex.conj_conj]
  have hre_p : (p.gain φ : ℂ).re = (starRingEnd ℂ m).re := by
    rw [← hpm, Complex.conj_conj]
  refine ⟨p, ⟨hp, fun q hq ↦ ?_⟩, Circle.coe_inj.mp hp_eq, fun q ⟨hq, hqmax⟩ ↦ ?_⟩
  · have hqle : (q.gain φ : ℂ).re ≤ (p.gain φ : ℂ).re := by
      calc (q.gain φ : ℂ).re ≤ (starRingEnd ℂ m).re := hspec1 q hq
        _ = (p.gain φ : ℂ).re := hre_p.symm
    exact hqle
  · rw [hcircle']
    refine hspec2 q hq (le_antisymm (hspec1 q hq) ?_)
    have hqp : (p.gain φ : ℂ).re ≤ (q.gain φ : ℂ).re := hqmax p hp
    rwa [hre_p] at hqp

/-- Maximum gain distance $d_{\max}^{<}(s, t) = \varphi_{\max}^{<}(s, t) \, d_G(s, t)$. -/
noncomputable def maxGainDist {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : ℂ :=
  auxMaxGain φ s t * (G.dist s t : ℂ)

/-- Minimum gain distance $d_{\min}^{<}(s, t) = \varphi_{\min}^{<}(s, t) \, d_G(s, t)$. -/
noncomputable def minGainDist {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : ℂ :=
  auxMinGain φ s t * (G.dist s t : ℂ)

/-- The maximum gain distance matrix $\mathcal{D}_{<}^{\max}(\Phi)$. -/
noncomputable def maxGainDistMatrix {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : Matrix V V ℂ :=
  Matrix.of fun s t ↦ maxGainDist φ s t

/-- The minimum gain distance matrix $\mathcal{D}_{<}^{\min}(\Phi)$. -/
noncomputable def minGainDistMatrix {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : Matrix V V ℂ :=
  Matrix.of fun s t ↦ minGainDist φ s t

@[simp, grind =]
theorem maxGainDistMatrix_apply {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) :
    maxGainDistMatrix φ s t = auxMaxGain φ s t * (G.dist s t : ℂ) := rfl

@[simp, grind =]
theorem minGainDistMatrix_apply {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) :
    minGainDistMatrix φ s t = auxMinGain φ s t * (G.dist s t : ℂ) := rfl

theorem maxGainDistMatrix_apply_self {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s : V) : maxGainDistMatrix φ s s = 0 := by simp

theorem minGainDistMatrix_apply_self {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s : V) : minGainDistMatrix φ s s = 0 := by simp

theorem isHermitian_maxGainDistMatrix {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : (maxGainDistMatrix φ).IsHermitian := by
  ext s t
  rw [Matrix.conjTranspose_apply, maxGainDistMatrix_apply, maxGainDistMatrix_apply,
    Complex.star_def, starRingEnd_apply, star_mul, ← starRingEnd_apply, auxMaxGain_symm φ s t,
    ← starRingEnd_apply, Complex.conj_natCast, Complex.conj_conj, G.dist_comm, mul_comm]

theorem isHermitian_minGainDistMatrix {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : (minGainDistMatrix φ).IsHermitian := by
  ext s t
  rw [Matrix.conjTranspose_apply, minGainDistMatrix_apply, minGainDistMatrix_apply,
    Complex.star_def, starRingEnd_apply, star_mul, ← starRingEnd_apply, auxMinGain_symm φ s t,
    ← starRingEnd_apply, Complex.conj_natCast, Complex.conj_conj, G.dist_comm, mul_comm]

/-- Norm of any entry of `maxGainDistMatrix φ` equals `(G.dist s t : ℝ)`. -/
theorem norm_maxGainDistMatrix_apply {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : ‖maxGainDistMatrix φ s t‖ = (G.dist s t : ℝ) := by
  by_cases hst : s = t
  · subst hst; simp
  · rw [maxGainDistMatrix_apply, norm_mul, norm_auxMaxGain_of_ne φ hst, one_mul,
      Complex.norm_natCast]

/-- Norm of any entry of `minGainDistMatrix φ` equals `(G.dist s t : ℝ)`. -/
theorem norm_minGainDistMatrix_apply {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (s t : V) : ‖minGainDistMatrix φ s t‖ = (G.dist s t : ℝ) := by
  by_cases hst : s = t
  · subst hst; simp
  · rw [minGainDistMatrix_apply, norm_mul, norm_auxMinGain_of_ne φ hst, one_mul,
      Complex.norm_natCast]

end AuxGains

/-! ### 4. Ordering Independence, Distance Compatibility, and Complete Gain Graphs -/

section CompatibilityAndComplete

/-- A unit gain graph `(G, φ)` with vertex ordering `<` is *ordering independent* if both
$\mathcal{D}_{<}^{\max}(\Phi) = \mathcal{D}_{<_r}^{\max}(\Phi)$ and
$\mathcal{D}_{<}^{\min}(\Phi) = \mathcal{D}_{<_r}^{\min}(\Phi)$. -/
def IsOrderingIndependent {V : Type*} [Finite V] [lo : LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : Prop :=
  maxGainDistMatrix φ = @maxGainDistMatrix V _ (reverseLinearOrder V) G φ ∧
    minGainDistMatrix φ = @minGainDistMatrix V _ (reverseLinearOrder V) G φ

/-- A unit gain graph `(G, φ)` with vertex ordering `<` is *distance compatible* if
$\mathcal{D}_{<}^{\max}(\Phi) = \mathcal{D}_{<}^{\min}(\Phi)$. -/
def IsDistanceCompatible {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : Prop :=
  maxGainDistMatrix φ = minGainDistMatrix φ

theorem isOrderingIndependent_def {V : Type*} [Finite V] [lo : LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) :
    IsOrderingIndependent φ =
      (maxGainDistMatrix φ = @maxGainDistMatrix V _ (reverseLinearOrder V) G φ ∧
        minGainDistMatrix φ = @minGainDistMatrix V _ (reverseLinearOrder V) G φ) := rfl

theorem isDistanceCompatible_def {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) :
    IsDistanceCompatible φ = (maxGainDistMatrix φ = minGainDistMatrix φ) := rfl

@[simp, grind =]
theorem isDistanceCompatible_iff {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) :
    IsDistanceCompatible φ ↔ maxGainDistMatrix φ = minGainDistMatrix φ := Iff.rfl

@[simp, grind =]
theorem isOrderingIndependent_iff {V : Type*} [Finite V] [lo : LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) :
    IsOrderingIndependent φ ↔
      maxGainDistMatrix φ = @maxGainDistMatrix V _ (reverseLinearOrder V) G φ ∧
        minGainDistMatrix φ = @minGainDistMatrix V _ (reverseLinearOrder V) G φ := Iff.rfl

private lemma auxMaxCircle_eq_auxMinCircle_of_maxGainDistMatrix_eq {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain)
    (heq : maxGainDistMatrix φ = minGainDistMatrix φ) (s t : V) :
    auxMaxCircle φ s t = auxMinCircle φ s t := by
  by_cases hst : s = t
  · subst hst; simp
  · have hd : (G.dist s t : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hG.pos_dist_of_ne hst).ne'
    have hent := congr_fun₂ heq s t
    rw [maxGainDistMatrix_apply, minGainDistMatrix_apply] at hent
    have hg := mul_right_cancel₀ hd hent
    rw [auxMaxGain_of_ne φ hst, auxMinGain_of_ne φ hst] at hg
    exact Circle.coe_inj.mp hg

private lemma le_auxMaxCircle_of_mem_of_lt {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) {s t : V} (hst : s < t)
    {p : G.Walk s t} (hp : p ∈ shortestWalkFinset G s t) :
    complexLexLE (p.gain φ : ℂ) (auxMaxCircle φ s t : ℂ) := by
  let _ := complexLexLinearOrder
  have hs := shortestWalkFinset_nonempty_of_connected hG s t
  have hval := coe_auxMaxCircle_of_lt φ hst hs
  dsimp only at hval
  change @LE.le ℂ complexLexLinearOrder.toLE (p.gain φ : ℂ) (auxMaxCircle φ s t : ℂ)
  rw [hval]
  exact @Finset.le_max' ℂ complexLexLinearOrder
    ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))) (p.gain φ : ℂ)
    (Finset.mem_image_of_mem _ hp)

private lemma auxMinCircle_le_of_mem_of_lt {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) {s t : V} (hst : s < t)
    {p : G.Walk s t} (hp : p ∈ shortestWalkFinset G s t) :
    complexLexLE (auxMinCircle φ s t : ℂ) (p.gain φ : ℂ) := by
  let _ := complexLexLinearOrder
  have hs := shortestWalkFinset_nonempty_of_connected hG s t
  have hval := coe_auxMinCircle_of_lt φ hst hs
  dsimp only at hval
  change @LE.le ℂ complexLexLinearOrder.toLE (auxMinCircle φ s t : ℂ) (p.gain φ : ℂ)
  rw [hval]
  exact @Finset.min'_le ℂ complexLexLinearOrder
    ((shortestWalkFinset G s t).image (fun p ↦ (p.gain φ : ℂ))) (p.gain φ : ℂ)
    (Finset.mem_image_of_mem _ hp)

/-- On a connected graph, distance compatibility is equivalent to every two shortest paths between
the same endpoints having the exact same gain in `φ` (in particular, independent of vertex
order). -/
theorem isDistanceCompatible_iff_shortest_walk_gain_eq {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) :
    IsDistanceCompatible φ ↔
      ∀ ⦃s t : V⦄ (p q : G.Walk s t),
        p ∈ shortestWalkFinset G s t → q ∈ shortestWalkFinset G s t → p.gain φ = q.gain φ := by
  constructor
  · intro hdc s t p q hp hq
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hcirc : auxMaxCircle φ s t = auxMinCircle φ s t :=
        auxMaxCircle_eq_auxMinCircle_of_maxGainDistMatrix_eq hG φ hdc s t
      have hp_eq : (p.gain φ : ℂ) = (auxMaxCircle φ s t : ℂ) :=
        complexLexLE_antisymm (le_auxMaxCircle_of_mem_of_lt hG φ hst hp)
          (hcirc ▸ auxMinCircle_le_of_mem_of_lt hG φ hst hp)
      have hq_eq : (q.gain φ : ℂ) = (auxMaxCircle φ s t : ℂ) :=
        complexLexLE_antisymm (le_auxMaxCircle_of_mem_of_lt hG φ hst hq)
          (hcirc ▸ auxMinCircle_le_of_mem_of_lt hG φ hst hq)
      exact Circle.coe_inj.mp (hp_eq.trans hq_eq.symm)
    · have hplen : p.length = 0 := by simpa using (mem_shortestWalkFinset_iff G p).mp hp
      have hqlen : q.length = 0 := by simpa using (mem_shortestWalkFinset_iff G q).mp hq
      cases p with
      | nil =>
        cases q with
        | nil => rfl
        | cons _ _ => simp at hqlen
      | cons _ _ => simp at hplen
    · have hcirc : auxMaxCircle φ t s = auxMinCircle φ t s :=
        auxMaxCircle_eq_auxMinCircle_of_maxGainDistMatrix_eq hG φ hdc t s
      have hpr := (reverse_mem_shortestWalkFinset_iff p).mpr hp
      have hqr := (reverse_mem_shortestWalkFinset_iff q).mpr hq
      have hpr_eq : (p.reverse.gain φ : ℂ) = (auxMaxCircle φ t s : ℂ) :=
        complexLexLE_antisymm (le_auxMaxCircle_of_mem_of_lt hG φ hts hpr)
          (hcirc ▸ auxMinCircle_le_of_mem_of_lt hG φ hts hpr)
      have hqr_eq : (q.reverse.gain φ : ℂ) = (auxMaxCircle φ t s : ℂ) :=
        complexLexLE_antisymm (le_auxMaxCircle_of_mem_of_lt hG φ hts hqr)
          (hcirc ▸ auxMinCircle_le_of_mem_of_lt hG φ hts hqr)
      have hrev := Circle.coe_inj.mp (hpr_eq.trans hqr_eq.symm)
      simpa using hrev
  · intro hall
    ext s t
    rw [maxGainDistMatrix_apply, minGainDistMatrix_apply]
    by_cases hst : s = t
    · subst hst; simp
    · rw [auxMaxGain_of_ne φ hst, auxMinGain_of_ne φ hst]
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · obtain ⟨p, hp, hpeq, _⟩ := auxMaxCircle_spec_of_lt hG φ hlt
        obtain ⟨q, hq, hqeq, _⟩ := auxMinCircle_spec_of_lt hG φ hlt
        rw [← hpeq, ← hqeq, hall p q hp.1 hq.1]
      · exact absurd rfl hst
      · obtain ⟨p, hp, hpeq, _⟩ := auxMaxCircle_spec_of_lt hG φ hgt
        obtain ⟨q, hq, hqeq, _⟩ := auxMinCircle_spec_of_lt hG φ hgt
        rw [auxMaxCircle_symm, auxMinCircle_symm, ← hpeq, ← hqeq, hall p q hp.1 hq.1]

/-- Any two vertex orderings agree on `maxGainDistMatrix` whenever `φ` is distance compatible. -/
theorem IsDistanceCompatible.maxGainDistMatrix_eq_of_linearOrder {V : Type*} [Finite V]
    [lo₁ : LinearOrder V] {G : SimpleGraph V} (hG : G.Connected)
    {φ : G.UnitGain} (hdc : @IsDistanceCompatible V _ lo₁ G φ) (lo₂ : LinearOrder V) :
    @maxGainDistMatrix V _ lo₁ G φ = @maxGainDistMatrix V _ lo₂ G φ := by
  have hall := (@isDistanceCompatible_iff_shortest_walk_gain_eq V _ lo₁ G hG φ).mp hdc
  ext s t
  change @maxGainDist V _ lo₁ G φ s t = @maxGainDist V _ lo₂ G φ s t
  simp only [maxGainDist]
  by_cases hst : s = t
  · subst hst; simp
  · rw [@auxMaxGain_of_ne V _ lo₁ G φ s t hst, @auxMaxGain_of_ne V _ lo₂ G φ s t hst]
    obtain ⟨p₁, hp₁, hpeq₁⟩ :
        ∃ p ∈ shortestWalkFinset G s t, p.gain φ = @auxMaxCircle V _ lo₁ G φ s t := by
      rcases @lt_trichotomy V lo₁ s t with hlt | rfl | hgt
      · obtain ⟨p, hp, hpeq, _⟩ := @auxMaxCircle_spec_of_lt V _ lo₁ G hG φ s t hlt
        exact ⟨p, hp.1, hpeq⟩
      · exact absurd rfl hst
      · obtain ⟨p, hp, hpeq, _⟩ := @auxMaxCircle_spec_of_lt V _ lo₁ G hG φ t s hgt
        refine ⟨p.reverse, (reverse_mem_shortestWalkFinset_iff p).mpr hp.1, ?_⟩
        rw [@auxMaxCircle_symm V _ lo₁ G φ t s, SimpleGraph.Walk.gain_reverse, hpeq]
    obtain ⟨p₂, hp₂, hpeq₂⟩ :
        ∃ p ∈ shortestWalkFinset G s t, p.gain φ = @auxMaxCircle V _ lo₂ G φ s t := by
      rcases @lt_trichotomy V lo₂ s t with hlt | rfl | hgt
      · obtain ⟨p, hp, hpeq, _⟩ := @auxMaxCircle_spec_of_lt V _ lo₂ G hG φ s t hlt
        exact ⟨p, hp.1, hpeq⟩
      · exact absurd rfl hst
      · obtain ⟨p, hp, hpeq, _⟩ := @auxMaxCircle_spec_of_lt V _ lo₂ G hG φ t s hgt
        refine ⟨p.reverse, (reverse_mem_shortestWalkFinset_iff p).mpr hp.1, ?_⟩
        rw [@auxMaxCircle_symm V _ lo₂ G φ t s, SimpleGraph.Walk.gain_reverse, hpeq]
    rw [← hpeq₁, ← hpeq₂, hall p₁ p₂ hp₁ hp₂]

/-- Distance compatibility with respect to one linear order implies distance compatibility with
respect to every linear order, and is equivalent to ordering-invariant uniqueness of shortest-path
gains. -/
theorem isDistanceCompatible_iff_forall_linearOrder {V : Type*} [Finite V]
    [lo₁ : LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) :
    @IsDistanceCompatible V _ lo₁ G φ ↔
      ∀ lo : LinearOrder V, @IsDistanceCompatible V _ lo G φ := by
  refine ⟨fun hdc lo ↦ ?_, fun h ↦ h lo₁⟩
  have hall := (@isDistanceCompatible_iff_shortest_walk_gain_eq V _ lo₁ G hG φ).mp hdc
  exact (@isDistanceCompatible_iff_shortest_walk_gain_eq V _ lo G hG φ).mpr hall

/-- Every distance compatible connected unit gain graph is vertex-ordering independent. -/
theorem IsDistanceCompatible.isOrderingIndependent {V : Type*} [Finite V]
    [lo₁ : LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hdc : @IsDistanceCompatible V _ lo₁ G φ) :
    @IsOrderingIndependent V _ lo₁ G φ := by
  have hlo : @IsDistanceCompatible V _ (reverseLinearOrder V) G φ :=
    (@isDistanceCompatible_iff_forall_linearOrder V _ lo₁ G hG φ).mp hdc
      (@reverseLinearOrder V lo₁)
  have hmax : @maxGainDistMatrix V _ lo₁ G φ =
      @maxGainDistMatrix V _ (@reverseLinearOrder V lo₁) G φ :=
    @IsDistanceCompatible.maxGainDistMatrix_eq_of_linearOrder V _ lo₁ G hG φ hdc
      (@reverseLinearOrder V lo₁)
  have hdc_eq : @maxGainDistMatrix V _ lo₁ G φ = @minGainDistMatrix V _ lo₁ G φ := hdc
  have hlo_eq :
      @maxGainDistMatrix V _ (@reverseLinearOrder V lo₁) G φ =
        @minGainDistMatrix V _ (@reverseLinearOrder V lo₁) G φ := hlo
  have hmin : @minGainDistMatrix V _ lo₁ G φ =
      @minGainDistMatrix V _ (@reverseLinearOrder V lo₁) G φ := by
    rw [← hdc_eq, hmax, hlo_eq]
  exact ⟨hmax, hmin⟩

/-- A balanced connected unit gain graph is always distance compatible. -/
theorem isDistanceCompatible_of_isBalanced {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hbal : φ.IsBalanced) : IsDistanceCompatible φ := by
  rw [isDistanceCompatible_iff_shortest_walk_gain_eq hG φ]
  intro s t p q _ _
  exact (SimpleGraph.UnitGain.isBalanced_iff_walk_gain_eq φ).mp hbal p q

/-- Switching preserves distance compatibility. -/
theorem IsDistanceCompatible.switch {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) (ζ : V → Circle) :
    IsDistanceCompatible (φ.switch ζ) := by
  rw [isDistanceCompatible_iff_shortest_walk_gain_eq hG] at hdc ⊢
  intro s t p q hp hq
  rw [SimpleGraph.Walk.gain_switch, SimpleGraph.Walk.gain_switch, hdc p q hp hq]

/-- Under distance compatibility, `maxGainDistMatrix (φ.switch ζ)` equals
`Uᴴ * maxGainDistMatrix φ * U` where `U = Matrix.diagonal (fun v ↦ (ζ v : ℂ))`. -/
theorem IsDistanceCompatible.maxGainDistMatrix_switch {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) (ζ : V → Circle) :
    maxGainDistMatrix (φ.switch ζ) =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * maxGainDistMatrix φ *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  have hsw : IsDistanceCompatible (φ.switch ζ) := hdc.switch hG ζ
  have hall_sw := (isDistanceCompatible_iff_shortest_walk_gain_eq hG (φ.switch ζ)).mp hsw
  ext s t
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    maxGainDistMatrix_apply, Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj]
  by_cases hst : s = t
  · subst hst; simp
  · rw [auxMaxGain_of_ne (φ.switch ζ) hst, auxMaxGain_of_ne φ hst]
    have hcirc : auxMaxCircle (φ.switch ζ) s t = (ζ s)⁻¹ * auxMaxCircle φ s t * ζ t := by
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · obtain ⟨p₁, hp₁, hp₁eq, _⟩ := auxMaxCircle_spec_of_lt hG (φ.switch ζ) hlt
        obtain ⟨p₂, hp₂, hp₂eq, _⟩ := auxMaxCircle_spec_of_lt hG φ hlt
        have hp_sw : p₁.gain (φ.switch ζ) = p₂.gain (φ.switch ζ) := hall_sw p₁ p₂ hp₁.1 hp₂.1
        rw [hp₁eq] at hp_sw
        rw [hp_sw, SimpleGraph.Walk.gain_switch, hp₂eq]
      · exact absurd rfl hst
      · obtain ⟨p₁, hp₁, hp₁eq, _⟩ := auxMaxCircle_spec_of_lt hG (φ.switch ζ) hgt
        obtain ⟨p₂, hp₂, hp₂eq, _⟩ := auxMaxCircle_spec_of_lt hG φ hgt
        have hp_sw : p₁.gain (φ.switch ζ) = p₂.gain (φ.switch ζ) := hall_sw p₁ p₂ hp₁.1 hp₂.1
        rw [auxMaxCircle_symm (φ.switch ζ) t s, auxMaxCircle_symm φ t s, ← hp₁eq, hp_sw,
          SimpleGraph.Walk.gain_switch, hp₂eq]
        apply Circle.ext
        simp only [Circle.coe_inv, Circle.coe_mul]
        field_simp [Circle.coe_ne_zero]
    rw [hcirc]
    simp only [Circle.coe_mul, Circle.coe_inv]
    ring

/-- The complete $\mathbb{T}$-gain graph $K^{\mathcal{D}^{\max}_{<}}(\Phi)$ on `(⊤ : SimpleGraph V)`
whose gain on `(s, t)` (`s ≠ t`) is $\varphi_{\max}^{<}(s, t)$. -/
noncomputable def maxCompleteUnitGain {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : (⊤ : SimpleGraph V).UnitGain where
  toFun s t _ := auxMaxCircle φ s t
  symm' _ _ _ := auxMaxCircle_symm φ _ _

/-- The complete $\mathbb{T}$-gain graph $K^{\mathcal{D}^{\min}_{<}}(\Phi)$ on `(⊤ : SimpleGraph V)`
whose gain on `(s, t)` (`s ≠ t`) is $\varphi_{\min}^{<}(s, t)$. -/
noncomputable def minCompleteUnitGain {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : (⊤ : SimpleGraph V).UnitGain where
  toFun s t _ := auxMinCircle φ s t
  symm' _ _ _ := auxMinCircle_symm φ _ _

@[simp, grind =]
theorem maxCompleteUnitGain_apply {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (h : (⊤ : SimpleGraph V).Adj s t) :
    (maxCompleteUnitGain φ).toFun s t h = auxMaxCircle φ s t := rfl

@[simp, grind =]
theorem minCompleteUnitGain_apply {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {s t : V} (h : (⊤ : SimpleGraph V).Adj s t) :
    (minCompleteUnitGain φ).toFun s t h = auxMinCircle φ s t := rfl

private lemma gain_eq_of_mem_shortestWalkFinset_of_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.UnitGain) {s t : V} (hadj : G.Adj s t) {p : G.Walk s t}
    (hp : p ∈ shortestWalkFinset G s t) : p.gain φ = φ.toFun s t hadj := by
  have hplen : p.length = 1 := by
    simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using (mem_shortestWalkFinset_iff G p).mp hp
  cases p with
  | nil => simp at hplen
  | cons h q =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_eq_right] at hplen
    cases q with
    | nil => simp
    | cons _ _ => simp at hplen

private lemma auxMaxCircle_eq_of_adj {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {u v : V} (huv : G.Adj u v) :
    auxMaxCircle φ u v = φ.toFun u v huv := by
  have _ := Fintype.ofFinite V
  classical
  have hconn_pair : ∀ a b : V, G.Adj a b → (shortestWalkFinset G a b).Nonempty := fun a b hab ↦
    ⟨hab.toWalk, (mem_shortestWalkFinset_iff G _).mpr
      (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr hab])⟩
  rcases lt_trichotomy u v with hlt | heq | hgt
  · have hne := hconn_pair u v huv
    let _ := complexLexLinearOrder
    have himg : (shortestWalkFinset G u v).image (fun p ↦ (p.gain φ : ℂ)) =
        {(φ.toFun u v huv : ℂ)} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact congrArg (fun c : Circle ↦ (c : ℂ))
          (gain_eq_of_mem_shortestWalkFinset_of_adj φ huv hp)
      · rintro rfl
        refine ⟨huv.toWalk, (mem_shortestWalkFinset_iff G _).mpr
          (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr huv]), ?_⟩
        simp
    apply Circle.coe_inj.mp
    rw [coe_auxMaxCircle_of_lt φ hlt hne]
    simp only [himg, Finset.max'_singleton]
  · exact absurd heq huv.ne
  · have hne := hconn_pair v u huv.symm
    let _ := complexLexLinearOrder
    have himg : (shortestWalkFinset G v u).image (fun p ↦ (p.gain φ : ℂ)) =
        {(φ.toFun v u huv.symm : ℂ)} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact congrArg (fun c : Circle ↦ (c : ℂ))
          (gain_eq_of_mem_shortestWalkFinset_of_adj φ huv.symm hp)
      · rintro rfl
        refine ⟨huv.symm.toWalk, (mem_shortestWalkFinset_iff G _).mpr
          (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm]), ?_⟩
        simp
    have hvu : auxMaxCircle φ v u = φ.toFun v u huv.symm := by
      apply Circle.coe_inj.mp
      rw [coe_auxMaxCircle_of_lt φ hgt hne]
      simp only [himg, Finset.max'_singleton]
    rw [auxMaxCircle_symm φ v u, hvu, ← φ.apply_symm huv.symm]

private lemma auxMinCircle_eq_of_adj {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) {u v : V} (huv : G.Adj u v) :
    auxMinCircle φ u v = φ.toFun u v huv := by
  have _ := Fintype.ofFinite V
  classical
  have hconn_pair : ∀ a b : V, G.Adj a b → (shortestWalkFinset G a b).Nonempty := fun a b hab ↦
    ⟨hab.toWalk, (mem_shortestWalkFinset_iff G _).mpr
      (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr hab])⟩
  rcases lt_trichotomy u v with hlt | heq | hgt
  · have hne := hconn_pair u v huv
    let _ := complexLexLinearOrder
    have himg : (shortestWalkFinset G u v).image (fun p ↦ (p.gain φ : ℂ)) =
        {(φ.toFun u v huv : ℂ)} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact congrArg (fun c : Circle ↦ (c : ℂ))
          (gain_eq_of_mem_shortestWalkFinset_of_adj φ huv hp)
      · rintro rfl
        refine ⟨huv.toWalk, (mem_shortestWalkFinset_iff G _).mpr
          (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr huv]), ?_⟩
        simp
    apply Circle.coe_inj.mp
    rw [coe_auxMinCircle_of_lt φ hlt hne]
    simp only [himg, Finset.min'_singleton]
  · exact absurd heq huv.ne
  · have hne := hconn_pair v u huv.symm
    let _ := complexLexLinearOrder
    have himg : (shortestWalkFinset G v u).image (fun p ↦ (p.gain φ : ℂ)) =
        {(φ.toFun v u huv.symm : ℂ)} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact congrArg (fun c : Circle ↦ (c : ℂ))
          (gain_eq_of_mem_shortestWalkFinset_of_adj φ huv.symm hp)
      · rintro rfl
        refine ⟨huv.symm.toWalk, (mem_shortestWalkFinset_iff G _).mpr
          (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm]), ?_⟩
        simp
    have hvu : auxMinCircle φ v u = φ.toFun v u huv.symm := by
      apply Circle.coe_inj.mp
      rw [coe_auxMinCircle_of_lt φ hgt hne]
      simp only [himg, Finset.min'_singleton]
    rw [auxMinCircle_symm φ v u, hvu, ← φ.apply_symm huv.symm]

/-- On every edge of `G`, the pullback of `maxCompleteUnitGain φ` along `Hom.ofLE le_top`
recovers `φ` itself. -/
theorem pullback_maxCompleteUnitGain_eq {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : (maxCompleteUnitGain φ).pullback (SimpleGraph.Hom.ofLE le_top) = φ := by
  refine SimpleGraph.UnitGain.ext_apply_iff.mpr fun u v huv ↦ ?_
  exact auxMaxCircle_eq_of_adj φ huv

/-- On every edge of `G`, the pullback of `minCompleteUnitGain φ` along `Hom.ofLE le_top`
recovers `φ` itself. -/
theorem pullback_minCompleteUnitGain_eq {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) : (minCompleteUnitGain φ).pullback (SimpleGraph.Hom.ofLE le_top) = φ := by
  refine SimpleGraph.UnitGain.ext_apply_iff.mpr fun u v huv ↦ ?_
  exact auxMinCircle_eq_of_adj φ huv

/-- When `φ` is distance compatible on a connected graph `G`, `maxCompleteUnitGain φ` and
`minCompleteUnitGain φ` coincide. -/
theorem IsDistanceCompatible.maxCompleteUnitGain_eq_minCompleteUnitGain {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) : maxCompleteUnitGain φ = minCompleteUnitGain φ := by
  refine SimpleGraph.UnitGain.ext_apply_iff.mpr fun u v _ ↦ ?_
  exact auxMaxCircle_eq_auxMinCircle_of_maxGainDistMatrix_eq hG φ hdc u v

/-- Balancing of `maxCompleteUnitGain φ` implies balancing of `φ` via subgraph pullback. -/
theorem isBalanced_of_isBalanced_maxCompleteUnitGain {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {φ : G.UnitGain} (hbal : (maxCompleteUnitGain φ).IsBalanced) :
    φ.IsBalanced := by
  rw [← pullback_maxCompleteUnitGain_eq φ]
  exact hbal.pullback (SimpleGraph.Hom.ofLE le_top)

/-- Balancing of `minCompleteUnitGain φ` implies balancing of `φ` via subgraph pullback. -/
theorem isBalanced_of_isBalanced_minCompleteUnitGain {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {φ : G.UnitGain} (hbal : (minCompleteUnitGain φ).IsBalanced) :
    φ.IsBalanced := by
  rw [← pullback_minCompleteUnitGain_eq φ]
  exact hbal.pullback (SimpleGraph.Hom.ofLE le_top)

/-- If `(G, φ)` is balanced and `G` is connected, then `maxCompleteUnitGain φ` is balanced
(and switching equivalent to `1` via the same potential). -/
theorem isBalanced_maxCompleteUnitGain_of_isBalanced {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hbal : φ.IsBalanced) : (maxCompleteUnitGain φ).IsBalanced := by
  have _ := Fintype.ofFinite V
  classical
  rw [SimpleGraph.UnitGain.isBalanced_iff_exists_potential] at hbal ⊢
  obtain ⟨ζ, hζ⟩ := hbal
  have hwalk : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.gain φ = ζ u * (ζ v)⁻¹ := by
    intro u v p
    induction p with
    | nil => simp
    | cons hadj q ih =>
      rw [SimpleGraph.Walk.gain_cons, hζ _ _ hadj, ih]
      apply Circle.ext; simp [mul_assoc]
  refine ⟨ζ, fun u v huv ↦ ?_⟩
  rw [maxCompleteUnitGain_apply]
  rcases lt_trichotomy u v with hlt | heq | hgt
  · obtain ⟨p, _, hpeq, _⟩ := auxMaxCircle_spec_of_lt hG φ hlt
    rw [← hpeq, hwalk p]
  · exact absurd heq huv
  · obtain ⟨p, _, hpeq, _⟩ := auxMaxCircle_spec_of_lt hG φ hgt
    rw [auxMaxCircle_symm, ← hpeq, hwalk p]
    apply Circle.ext; simp

/-- If `(G, φ)` is balanced and `G` is connected, then `minCompleteUnitGain φ` is balanced. -/
theorem isBalanced_minCompleteUnitGain_of_isBalanced {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hbal : φ.IsBalanced) : (minCompleteUnitGain φ).IsBalanced := by
  rw [← (isDistanceCompatible_of_isBalanced hG hbal).maxCompleteUnitGain_eq_minCompleteUnitGain hG]
  exact isBalanced_maxCompleteUnitGain_of_isBalanced hG hbal

end CompatibilityAndComplete

/-! ### 5. Gain Distance Laplacians, Signless Laplacians, and Weighted Laplacian Bridges -/

section GainDistanceLaplacians

section Weight

variable {V : Type*}

/-- Symmetric `Sym2 V`-valued distance weight `w({u, v}) = d_G(u, v)`. -/
noncomputable def distWeight (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (G.dist u v : ℝ), fun _ _ ↦ by dsimp; rw [G.dist_comm]⟩

@[simp, grind =]
theorem distWeight_mk (G : SimpleGraph V) (u v : V) :
    distWeight G s(u, v) = (G.dist u v : ℝ) := rfl

theorem distWeight_pos_of_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 < distWeight G e := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := ((⊤ : SimpleGraph V).mem_edgeFinset.mp he)
    rw [distWeight_mk, Nat.cast_pos]
    exact hG.pos_dist_of_ne huv

end Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum gain distance Laplacian matrix
$\mathcal{DL}_{<}^{\max}(\Phi) = \mathrm{Tr}(G) - \mathcal{D}_{<}^{\max}(\Phi)$. -/
noncomputable def gainDistLapMax [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    Matrix V V ℂ :=
  G.transmissionMatrix ℂ - maxGainDistMatrix φ

/-- Minimum gain distance Laplacian matrix
$\mathcal{DL}_{<}^{\min}(\Phi) = \mathrm{Tr}(G) - \mathcal{D}_{<}^{\min}(\Phi)$. -/
noncomputable def gainDistLapMin [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    Matrix V V ℂ :=
  G.transmissionMatrix ℂ - minGainDistMatrix φ

/-- Maximum gain distance signless Laplacian matrix
$\mathcal{DQ}_{<}^{\max}(\Phi) = \mathrm{Tr}(G) + \mathcal{D}_{<}^{\max}(\Phi)$. -/
noncomputable def gainDistSignlessLapMax [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    Matrix V V ℂ :=
  G.transmissionMatrix ℂ + maxGainDistMatrix φ

/-- Minimum gain distance signless Laplacian matrix
$\mathcal{DQ}_{<}^{\min}(\Phi) = \mathrm{Tr}(G) + \mathcal{D}_{<}^{\min}(\Phi)$. -/
noncomputable def gainDistSignlessLapMin [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    Matrix V V ℂ :=
  G.transmissionMatrix ℂ + minGainDistMatrix φ

theorem gainDistLapMax_def [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    gainDistLapMax φ = G.transmissionMatrix ℂ - maxGainDistMatrix φ := rfl
theorem gainDistLapMin_def [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    gainDistLapMin φ = G.transmissionMatrix ℂ - minGainDistMatrix φ := rfl
theorem gainDistSignlessLapMax_def [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    gainDistSignlessLapMax φ = G.transmissionMatrix ℂ + maxGainDistMatrix φ := rfl
theorem gainDistSignlessLapMin_def [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    gainDistSignlessLapMin φ = G.transmissionMatrix ℂ + minGainDistMatrix φ := rfl

@[simp] theorem gainDistLapMax_apply_self [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain)
    (v : V) : gainDistLapMax φ v v = (G.transmission v : ℂ) := by simp [gainDistLapMax]

@[simp] theorem gainDistLapMin_apply_self [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain)
    (v : V) : gainDistLapMin φ v v = (G.transmission v : ℂ) := by simp [gainDistLapMin]

theorem gainDistLapMax_apply_of_ne [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) {u v : V}
    (h : u ≠ v) :
    gainDistLapMax φ u v = -(G.dist u v : ℂ) * (auxMaxCircle φ u v : ℂ) := by
  simp [gainDistLapMax, h, maxGainDistMatrix_apply, auxMaxGain_of_ne φ h, mul_comm, neg_mul]

theorem gainDistLapMin_apply_of_ne [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) {u v : V}
    (h : u ≠ v) :
    gainDistLapMin φ u v = -(G.dist u v : ℂ) * (auxMinCircle φ u v : ℂ) := by
  simp [gainDistLapMin, h, minGainDistMatrix_apply, auxMinGain_of_ne φ h, mul_comm, neg_mul]

@[simp]
theorem gainDistSignlessLapMax_apply_self [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain)
    (v : V) : gainDistSignlessLapMax φ v v = (G.transmission v : ℂ) := by
  simp [gainDistSignlessLapMax]

@[simp]
theorem gainDistSignlessLapMin_apply_self [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain)
    (v : V) : gainDistSignlessLapMin φ v v = (G.transmission v : ℂ) := by
  simp [gainDistSignlessLapMin]

theorem gainDistSignlessLapMax_apply_of_ne [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain)
    {u v : V} (h : u ≠ v) :
    gainDistSignlessLapMax φ u v = (G.dist u v : ℂ) * (auxMaxCircle φ u v : ℂ) := by
  simp [gainDistSignlessLapMax, h, maxGainDistMatrix_apply, auxMaxGain_of_ne φ h, mul_comm]

theorem gainDistSignlessLapMin_apply_of_ne [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain)
    {u v : V} (h : u ≠ v) :
    gainDistSignlessLapMin φ u v = (G.dist u v : ℂ) * (auxMinCircle φ u v : ℂ) := by
  simp [gainDistSignlessLapMin, h, minGainDistMatrix_apply, auxMinGain_of_ne φ h, mul_comm]

/-- Identification of `gainDistLapMax φ` as the weighted unit-gain Laplacian
`(maxCompleteUnitGain φ).weightedLapMatrix (distWeight G)` on the complete graph `⊤`. -/
theorem gainDistLapMax_eq_weightedLapMatrix [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) :
    gainDistLapMax φ = (maxCompleteUnitGain φ).weightedLapMatrix (distWeight G) := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [gainDistLapMax_apply_self, SimpleGraph.UnitGain.weightedLapMatrix_apply_self,
      G.transmission_def, Nat.cast_sum]
    have hdiag : (∑ w : V, (G.dist u w : ℂ)) =
        ∑ w : V, if (⊤ : SimpleGraph V).Adj u w then ((distWeight G s(u, w) : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u = w
      · subst huw; simp
      · have hadj : (⊤ : SimpleGraph V).Adj u w := huw
        simp [hadj]
    convert hdiag using 1
  · rw [gainDistLapMax_apply_of_ne φ huv,
      SimpleGraph.UnitGain.weightedLapMatrix_apply_of_ne _ _ huv]
    have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    simp [hadj]

/-- Identification of `gainDistLapMin φ` as the weighted unit-gain Laplacian
`(minCompleteUnitGain φ).weightedLapMatrix (distWeight G)` on the complete graph `⊤`. -/
theorem gainDistLapMin_eq_weightedLapMatrix [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) :
    gainDistLapMin φ = (minCompleteUnitGain φ).weightedLapMatrix (distWeight G) := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [gainDistLapMin_apply_self, SimpleGraph.UnitGain.weightedLapMatrix_apply_self,
      G.transmission_def, Nat.cast_sum]
    have hdiag : (∑ w : V, (G.dist u w : ℂ)) =
        ∑ w : V, if (⊤ : SimpleGraph V).Adj u w then ((distWeight G s(u, w) : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u = w
      · subst huw; simp
      · have hadj : (⊤ : SimpleGraph V).Adj u w := huw
        simp [hadj]
    convert hdiag using 1
  · rw [gainDistLapMin_apply_of_ne φ huv,
      SimpleGraph.UnitGain.weightedLapMatrix_apply_of_ne _ _ huv]
    have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    simp [hadj]

theorem isHermitian_gainDistLapMax [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    (gainDistLapMax φ).IsHermitian := by
  classical
  rw [gainDistLapMax_eq_weightedLapMatrix]
  exact (maxCompleteUnitGain φ).isHermitian_weightedLapMatrix (distWeight G)

theorem isHermitian_gainDistLapMin [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    (gainDistLapMin φ).IsHermitian := by
  classical
  rw [gainDistLapMin_eq_weightedLapMatrix]
  exact (minCompleteUnitGain φ).isHermitian_weightedLapMatrix (distWeight G)

/-- Entrywise modulus of `gainDistLapMax φ` equals `G.distSignlessLapMatrix ℝ` everywhere. -/
theorem norm_gainDistLapMax_eq_distSignlessLapMatrix [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (i j : V) :
    ‖gainDistLapMax φ i j‖ = G.distSignlessLapMatrix ℝ i j := by
  by_cases hij : i = j
  · subst hij
    rw [gainDistLapMax_apply_self, SimpleGraph.distSignlessLapMatrix_apply_eq,
      Complex.norm_natCast]
  · rw [gainDistLapMax_apply_of_ne φ hij, SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ hij,
      norm_mul, norm_neg, Complex.norm_natCast, Circle.norm_coe, mul_one]

/-- Entrywise modulus of `gainDistLapMin φ` equals `G.distSignlessLapMatrix ℝ` everywhere. -/
theorem norm_gainDistLapMin_eq_distSignlessLapMatrix [LinearOrder V] {G : SimpleGraph V}
    (φ : G.UnitGain) (i j : V) :
    ‖gainDistLapMin φ i j‖ = G.distSignlessLapMatrix ℝ i j := by
  by_cases hij : i = j
  · subst hij
    rw [gainDistLapMin_apply_self, SimpleGraph.distSignlessLapMatrix_apply_eq,
      Complex.norm_natCast]
  · rw [gainDistLapMin_apply_of_ne φ hij, SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ hij,
      norm_mul, norm_neg, Complex.norm_natCast, Circle.norm_coe, mul_one]

/-- For the trivial unit gain `1` on a connected graph `G`, `gainDistLapMax (1 : G.UnitGain)`
coincides with `G.distLapMatrix ℂ`. -/
theorem gainDistLapMax_one_eq_distLapMatrix [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) :
    gainDistLapMax (1 : G.UnitGain) = G.distLapMatrix ℂ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [gainDistLapMax_apply_of_ne _ huv, SimpleGraph.distLapMatrix_apply_of_ne G ℂ huv]
    have hcirc : auxMaxCircle (1 : G.UnitGain) u v = 1 := by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · obtain ⟨p, _, hpeq, _⟩ := auxMaxCircle_spec_of_lt hG (1 : G.UnitGain) hlt
        rw [← hpeq, SimpleGraph.Walk.gain_one]
      · exact absurd rfl huv
      · obtain ⟨p, _, hpeq, _⟩ := auxMaxCircle_spec_of_lt hG (1 : G.UnitGain) hgt
        rw [auxMaxCircle_symm, ← hpeq, SimpleGraph.Walk.gain_one, inv_one]
    rw [hcirc, Circle.coe_one, mul_one]

/-- For the trivial unit gain `1` on a connected graph `G`, `gainDistLapMin (1 : G.UnitGain)`
coincides with `G.distLapMatrix ℂ`. -/
theorem gainDistLapMin_one_eq_distLapMatrix [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) :
    gainDistLapMin (1 : G.UnitGain) = G.distLapMatrix ℂ := by
  have hdc : IsDistanceCompatible (1 : G.UnitGain) :=
    isDistanceCompatible_of_isBalanced hG SimpleGraph.UnitGain.isBalanced_one
  have hdc_eq : maxGainDistMatrix (1 : G.UnitGain) = minGainDistMatrix (1 : G.UnitGain) := hdc
  have heq : gainDistLapMax (1 : G.UnitGain) = gainDistLapMin (1 : G.UnitGain) := by
    rw [gainDistLapMax, gainDistLapMin, hdc_eq]
  rw [← heq, gainDistLapMax_one_eq_distLapMatrix hG]

/-- Under distance compatibility, switching by `ζ` conjugates `gainDistLapMax φ` by
`U = Matrix.diagonal (fun v ↦ (ζ v : ℂ))`. -/
theorem IsDistanceCompatible.gainDistLapMax_switch [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) (ζ : V → Circle) :
    gainDistLapMax (φ.switch ζ) =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * gainDistLapMax φ *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  have htr :
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * G.transmissionMatrix ℂ *
          (Matrix.diagonal fun v ↦ (ζ v : ℂ)) = G.transmissionMatrix ℂ := by
    ext u v
    simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj]
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.transmissionMatrix_apply_eq, Circle.coe_inv]
      rw [mul_right_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    · simp [SimpleGraph.transmissionMatrix_apply_ne G ℂ huv]
  rw [gainDistLapMax, gainDistLapMax, hdc.maxGainDistMatrix_switch hG ζ,
    Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  exact htr.symm

end GainDistanceLaplacians

end Papers.arxiv_2507_21345

