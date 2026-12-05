module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialSet.SemiSimplicialHomology
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Data.Int.Interval

/-!
# Zigzag `Δ`-Complexes, Prism Cell Complexes, and Interlevel Homology Isomorphisms

Foundational geometric and chain-level setup from Sections 2 and 3 of Tamal K. Dey, Tao Hou, and
Dmitriy Morozov, *Apex Representatives* (`arXiv:2502.17704v1`):

1. **Zigzag `Δ`-complexes (`ZigzagDeltaComplex`)**: zigzag filtration `K_0 → K_1 ← ⋯ ← K_n` on a
   total semi-simplicial set `K` with presence intervals `T(σ) = [minTime σ, maxTime σ]`
   (`rmk:generic-time-intervals`) and strict face nesting (`eq:face-nests`); slices `K_t`,
   sublevels `K_{-1}^i`, superlevels `K_j^{n+1}`, intervals `K[b, d]`, `eq:bdry-sub`, `eq:sup-sub`,
   and relative-cycle predicates.
2. **Prism cell complex `K̄` (`PrismCell`, `prismChainComplex`, `eq:prism`)**: cellular chain
   complex `C_•(K̄; R)` spanned by vertical cells `σ × t` and horizontal cells `σ × [k, k + 1]`,
   boundary vanishing `∂_p ∘ ∂_{p+1} = 0`, integer interlevel subcomplexes `prismInterlevel`, and
   the four quadrant relative homology groups.
3. **Vertical and oriented horizontal lifts (`vertLift`, `horizSegLift`)**: `c × t` and
   `c × [i, j]` with `∂(σ × [i, j]) = σ × j - σ × i - ∂σ × [i, j]`.
4. **Zigzag homology isomorphisms**: slice chain isomorphism `C_•(K_t; R) ≅ C_•(K̄[t, t]; R)` and
   deformation-retraction `HomotopyEquiv`s for `K̄[2i, 2i+1]` and `K̄[2i-1, 2i]`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace Papers.arxiv_2502_17704

universe v u

/-! ### 1. Zigzag `Δ`-Complexes and Base Sublevel / Superlevel Subcomplexes -/

/-- A zigzag `Δ`-complex `K_0 → K_1 ← K_2 → ⋯ ← K_n` on a total semi-simplicial set `complex`
with presence intervals `T(σ) = [minTime σ, maxTime σ]` (`rmk:generic-time-intervals`) and strict
face nesting (`eq:face-nests`). -/
structure ZigzagDeltaComplex : Type (u + 1) where
  /-- Total underlying `Δ`-complex `K = ⋃_i K_i`. -/
  complex : SemiSimplicialSet.{u}
  /-- Number of steps `n` in `K_0 → K_1 ← ⋯ ← K_n`. -/
  length : ℕ
  /-- Left endpoint `min T(σ)` of the presence interval of `σ`. -/
  minTime : ∀ {p : ℕ}, complex.obj (Opposite.op ⦋p⦌ₛ) → ℤ
  /-- Right endpoint `max T(σ)` of the presence interval of `σ`. -/
  maxTime : ∀ {p : ℕ}, complex.obj (Opposite.op ⦋p⦌ₛ) → ℤ
  /-- Every simplex appears at time `≥ 0`. -/
  minTime_nonneg : ∀ {p : ℕ} (σ : complex.obj (Opposite.op ⦋p⦌ₛ)), 0 ≤ minTime σ
  /-- Non-degenerate presence intervals `min T(σ) < max T(σ)` (`rmk:generic-time-intervals`). -/
  minTime_lt_maxTime : ∀ {p : ℕ} (σ : complex.obj (Opposite.op ⦋p⦌ₛ)), minTime σ < maxTime σ
  /-- Every simplex disappears by time `n = length`. -/
  maxTime_le_length : ∀ {p : ℕ} (σ : complex.obj (Opposite.op ⦋p⦌ₛ)), maxTime σ ≤ length
  /-- Strict lower endpoint nesting on faces (`eq:face-nests`): `min(∂_i τ) < min(τ)`. -/
  face_minTime_lt : ∀ {p : ℕ} (i : Fin (p + 2)) (τ : complex.obj (Opposite.op ⦋p + 1⦌ₛ)),
    minTime (SemiSimplicialSet.face complex i τ) < minTime τ
  /-- Strict upper endpoint nesting on faces (`eq:face-nests`): `max(τ) < max(∂_i τ)`. -/
  face_maxTime_lt : ∀ {p : ℕ} (i : Fin (p + 2)) (τ : complex.obj (Opposite.op ⦋p + 1⦌ₛ)),
    maxTime τ < maxTime (SemiSimplicialSet.face complex i τ)
  /-- Forward inclusion `K_{2i} ⊆ K_{2i+1}` (`eq:space-zigzag`). -/
  even_le_succ : ∀ {p : ℕ} (σ : complex.obj (Opposite.op ⦋p⦌ₛ)) (i : ℤ),
    0 ≤ 2 * i → 2 * i + 1 ≤ length → minTime σ ≤ 2 * i → 2 * i ≤ maxTime σ → 2 * i + 1 ≤ maxTime σ
  /-- Backward inclusion `K_{2i} ⊆ K_{2i-1}` (`eq:space-zigzag`). -/
  even_le_pred : ∀ {p : ℕ} (σ : complex.obj (Opposite.op ⦋p⦌ₛ)) (i : ℤ),
    1 ≤ 2 * i → 2 * i ≤ length → minTime σ ≤ 2 * i → 2 * i ≤ maxTime σ → minTime σ ≤ 2 * i - 1

namespace ZigzagDeltaComplex

/-- Type of `p`-simplices of `K.complex`. -/
abbrev Simplex (K : ZigzagDeltaComplex.{u}) (p : ℕ) : Type u := K.complex.obj (Opposite.op ⦋p⦌ₛ)
/-- Degree-`p` `R`-chains of `K.complex`. -/
abbrev Chain (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (p : ℕ) : Type (max u v) :=
  SemiSimplicialSet.Chain K.complex R p

section
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-- Weak lower endpoint monotonicity on faces: `min(∂_i τ) ≤ min(τ)`. -/
theorem face_minTime_le {p : ℕ} (i : Fin (p + 2)) (τ : K.Simplex (p + 1)) :
    K.minTime (SemiSimplicialSet.face K.complex i τ) ≤ K.minTime τ := (K.face_minTime_lt i τ).le
/-- Weak upper endpoint monotonicity on faces: `max(τ) ≤ max(∂_i τ)`. -/
theorem face_maxTime_ge {p : ℕ} (i : Fin (p + 2)) (τ : K.Simplex (p + 1)) :
    K.maxTime τ ≤ K.maxTime (SemiSimplicialSet.face K.complex i τ) := (K.face_maxTime_lt i τ).le

/-- Predicate `t ∈ T(σ) = [minTime σ, maxTime σ]` indicating that `σ` is present at time `t`. -/
def aliveAt {p : ℕ} (σ : K.Simplex p) (t : ℤ) : Prop := K.minTime σ ≤ t ∧ t ≤ K.maxTime σ
/-- Definitional characterization of `aliveAt`. -/
@[simp, grind =] theorem aliveAt_iff {p : ℕ} (σ : K.Simplex p) (t : ℤ) :
    K.aliveAt σ t ↔ K.minTime σ ≤ t ∧ t ≤ K.maxTime σ := by rw [aliveAt]
/-- If `τ` is alive at time `t`, every face `∂_i τ` is also alive at time `t`. -/
theorem aliveAt_face_of_aliveAt {p : ℕ} (i : Fin (p + 2)) {τ : K.Simplex (p + 1)} {t : ℤ}
    (ht : K.aliveAt τ t) : K.aliveAt (SemiSimplicialSet.face K.complex i τ) t := by
  rw [aliveAt_iff] at ht ⊢
  exact ⟨(K.face_minTime_le i τ).trans ht.1, ht.2.trans (K.face_maxTime_ge i τ)⟩

/-- Time-`t` slice subcomplex `K_t = K[t, t] = {σ ∈ K | t ∈ T(σ)}`. -/
def atTime (t : ℤ) : SemiSimplicialSet.Subcomplex K.complex where
  simplices _ := {σ | K.aliveAt σ t}
  face_mem i _ hσ := K.aliveAt_face_of_aliveAt i hσ
/-- Membership in `K.atTime t`. -/
@[simp, grind =] theorem mem_atTime_iff (t : ℤ) {p : ℕ} (σ : K.Simplex p) :
    σ ∈ (K.atTime t).simplices p ↔ K.minTime σ ≤ t ∧ t ≤ K.maxTime σ := by
  rw [atTime]; exact K.aliveAt_iff σ t

/-- Sublevel subcomplex `K_{-1}^i = {σ ∈ K | min(σ) ≤ i}`. -/
def sublevel (i : ℤ) : SemiSimplicialSet.Subcomplex K.complex where
  simplices _ := {σ | K.minTime σ ≤ i}
  face_mem _ _ hσ := (K.face_minTime_le _ _).trans hσ
/-- Membership in `K.sublevel i`. -/
@[simp, grind =] theorem mem_sublevel_iff (i : ℤ) {p : ℕ} (σ : K.Simplex p) :
    σ ∈ (K.sublevel i).simplices p ↔ K.minTime σ ≤ i := by rw [sublevel]; rfl

/-- Superlevel subcomplex `K_j^{n+1} = {σ ∈ K | j ≤ max(σ)}`. -/
def superlevel (j : ℤ) : SemiSimplicialSet.Subcomplex K.complex where
  simplices _ := {σ | j ≤ K.maxTime σ}
  face_mem _ _ hσ := hσ.trans (K.face_maxTime_ge _ _)
/-- Membership in `K.superlevel j`. -/
@[simp, grind =] theorem mem_superlevel_iff (j : ℤ) {p : ℕ} (σ : K.Simplex p) :
    σ ∈ (K.superlevel j).simplices p ↔ j ≤ K.maxTime σ := by rw [superlevel]; rfl

/-- Interval subcomplex `K[b, d] = K_b^{n+1} ∩ K_{-1}^d`. -/
def intervalSubcomplex (b d : ℤ) : SemiSimplicialSet.Subcomplex K.complex :=
  K.superlevel b ⊓ K.sublevel d
/-- Definitional unfolding of `intervalSubcomplex`. -/
theorem intervalSubcomplex_def (b d : ℤ) :
    K.intervalSubcomplex b d = K.superlevel b ⊓ K.sublevel d := by rw [intervalSubcomplex]
/-- Membership in `K.intervalSubcomplex b d`. -/
@[simp, grind =] theorem mem_intervalSubcomplex_iff (b d : ℤ) {p : ℕ} (σ : K.Simplex p) :
    σ ∈ (K.intervalSubcomplex b d).simplices p ↔ b ≤ K.maxTime σ ∧ K.minTime σ ≤ d := by
  rw [intervalSubcomplex_def, SemiSimplicialSet.Subcomplex.simplices_inf, Set.mem_inter_iff,
    mem_superlevel_iff, mem_sublevel_iff]

/-- Monotonicity of `K.sublevel`. -/
theorem sublevel_mono {i₁ i₂ : ℤ} (h : i₁ ≤ i₂) : K.sublevel i₁ ≤ K.sublevel i₂ :=
  fun _ σ hσ ↦ ((K.mem_sublevel_iff i₁ σ).mp hσ).trans h
/-- Antitonicity of `K.superlevel`. -/
theorem superlevel_antitone {j₁ j₂ : ℤ} (h : j₁ ≤ j₂) : K.superlevel j₂ ≤ K.superlevel j₁ :=
  fun _ σ hσ ↦ h.trans ((K.mem_superlevel_iff j₂ σ).mp hσ)
/-- Identification `K_t = K[t, t]`. -/
theorem atTime_eq_intervalSubcomplex (t : ℤ) : K.atTime t = K.intervalSubcomplex t t := by
  ext p σ; simp only [mem_atTime_iff, mem_intervalSubcomplex_iff]; exact and_comm
/-- For `i < 0`, `K_{-1}^i = ⊥`. -/
theorem sublevel_eq_bot_of_lt_zero {i : ℤ} (hi : i < 0) : K.sublevel i = ⊥ := by
  ext p σ; simp only [mem_sublevel_iff, SemiSimplicialSet.Subcomplex.simplices_bot,
    Set.mem_empty_iff_false, iff_false, not_le]; exact hi.trans_le (K.minTime_nonneg σ)
/-- At `i = -1`, `K_{-1}^{-1} = ⊥`. -/
@[simp] theorem sublevel_neg_one_eq_bot : K.sublevel (-1) = ⊥ :=
  K.sublevel_eq_bot_of_lt_zero (by omega)
/-- For `length - 1 ≤ i`, `K_{-1}^i = ⊤`. -/
theorem sublevel_eq_top_of_length_sub_one_le {i : ℤ} (hi : (K.length : ℤ) - 1 ≤ i) :
    K.sublevel i = ⊤ := by
  ext p σ; simp only [mem_sublevel_iff, SemiSimplicialSet.Subcomplex.simplices_top, Set.mem_univ,
    iff_true]; have h1 := K.minTime_lt_maxTime σ; have h2 := K.maxTime_le_length σ; omega
/-- At `i = length`, `K_{-1}^n = ⊤`. -/
@[simp] theorem sublevel_length_eq_top : K.sublevel K.length = ⊤ :=
  K.sublevel_eq_top_of_length_sub_one_le (by omega)
/-- For `j ≤ 1`, `K_j^{n+1} = ⊤`. -/
theorem superlevel_eq_top_of_le_one {j : ℤ} (hj : j ≤ 1) : K.superlevel j = ⊤ := by
  ext p σ; simp only [mem_superlevel_iff, SemiSimplicialSet.Subcomplex.simplices_top, Set.mem_univ,
    iff_true]; have h1 := K.minTime_nonneg σ; have h2 := K.minTime_lt_maxTime σ; omega
/-- At `j = 0`, `K_0^{n+1} = ⊤`. -/
@[simp] theorem superlevel_zero_eq_top : K.superlevel 0 = ⊤ :=
  K.superlevel_eq_top_of_le_one (by omega)
/-- For `length < j`, `K_j^{n+1} = ⊥`. -/
theorem superlevel_eq_bot_of_length_lt {j : ℤ} (hj : (K.length : ℤ) < j) : K.superlevel j = ⊥ := by
  ext p σ; simp only [mem_superlevel_iff, SemiSimplicialSet.Subcomplex.simplices_bot,
    Set.mem_empty_iff_false, iff_false, not_le]; exact (K.maxTime_le_length σ).trans_lt hj
/-- At `j = length + 1`, `K_{n+1}^{n+1} = ⊥`. -/
@[simp] theorem superlevel_length_add_one_eq_bot : K.superlevel ((K.length : ℤ) + 1) = ⊥ :=
  K.superlevel_eq_bot_of_length_lt (by omega)
/-- Forward inclusion `K_{2i} ≤ K_{2i+1}` (`eq:space-zigzag`). -/
theorem atTime_even_le_succ (i : ℤ) (hi0 : 0 ≤ 2 * i) (hi1 : 2 * i + 1 ≤ K.length) :
    K.atTime (2 * i) ≤ K.atTime (2 * i + 1) := fun _ σ hσ ↦ by
  rw [mem_atTime_iff] at hσ ⊢; exact ⟨by omega, K.even_le_succ σ i hi0 hi1 hσ.1 hσ.2⟩
/-- Backward inclusion `K_{2i} ≤ K_{2i-1}` (`eq:space-zigzag`). -/
theorem atTime_even_le_pred (i : ℤ) (hi0 : 1 ≤ 2 * i) (hi1 : 2 * i ≤ K.length) :
    K.atTime (2 * i) ≤ K.atTime (2 * i - 1) := fun _ σ hσ ↦ by
  rw [mem_atTime_iff] at hσ ⊢; exact ⟨K.even_le_pred σ i hi0 hi1 hσ.1 hσ.2, by omega⟩

/-- Strict lower-time drop under boundaries (`eq:bdry-sub` / `eq:face-nests`). -/
theorem boundary_mem_sublevel_sub_one (x : ℤ) (p : ℕ) {α : K.Chain R (p + 1)}
    (hα : α ∈ Finsupp.supported R R ((K.sublevel x).simplices (p + 1))) :
    SemiSimplicialSet.boundary K.complex R p α ∈
      Finsupp.supported R R ((K.sublevel (x - 1)).simplices p) := by
  rw [SemiSimplicialSet.boundary_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun τ hτ ↦ Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ?_)
  have hτx : K.minTime τ ≤ x := by simpa [mem_sublevel_iff] using hα hτ
  have hlt := K.face_minTime_lt i τ; rw [mem_sublevel_iff]; omega
/-- Chain-level sublevel closure (`eq:bdry-sub`): `α ⊆ K_{-1}^x → ∂α ⊆ K_{-1}^x`. -/
theorem boundary_mem_sublevel (x : ℤ) (p : ℕ) {α : K.Chain R (p + 1)}
    (hα : α ∈ Finsupp.supported R R ((K.sublevel x).simplices (p + 1))) :
    SemiSimplicialSet.boundary K.complex R p α ∈
      Finsupp.supported R R ((K.sublevel x).simplices p) :=
  Finsupp.supported_mono (K.sublevel_mono (by omega) p) (K.boundary_mem_sublevel_sub_one R x p hα)

/-- Strict upper-time rise under boundaries (`eq:face-nests`). -/
theorem boundary_mem_superlevel_add_one (x : ℤ) (p : ℕ) {α : K.Chain R (p + 1)}
    (hα : α ∈ Finsupp.supported R R ((K.superlevel x).simplices (p + 1))) :
    SemiSimplicialSet.boundary K.complex R p α ∈
      Finsupp.supported R R ((K.superlevel (x + 1)).simplices p) := by
  rw [SemiSimplicialSet.boundary_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun τ hτ ↦ Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ?_)
  have hτx : x ≤ K.maxTime τ := by simpa [mem_superlevel_iff] using hα hτ
  have hlt := K.face_maxTime_lt i τ; rw [mem_superlevel_iff]; omega
/-- Chain-level superlevel closure (`eq:bdry-sub`): `α ⊆ K_x^{n+1} → ∂α ⊆ K_x^{n+1}`. -/
theorem boundary_mem_superlevel (x : ℤ) (p : ℕ) {α : K.Chain R (p + 1)}
    (hα : α ∈ Finsupp.supported R R ((K.superlevel x).simplices (p + 1))) :
    SemiSimplicialSet.boundary K.complex R p α ∈
      Finsupp.supported R R ((K.superlevel x).simplices p) :=
  Finsupp.supported_mono (K.superlevel_antitone (by omega) p)
    (K.boundary_mem_superlevel_add_one R x p hα)

/-- Simplex-level complement inclusion (`eq:sup-sub`): `σ ∉ K_x^{n+1} → σ ∈ K_{-1}^{x - 1}`. -/
theorem mem_sublevel_sub_one_of_not_mem_superlevel (x : ℤ) {p : ℕ} {σ : K.Simplex p}
    (hσ : σ ∉ (K.superlevel x).simplices p) : σ ∈ (K.sublevel (x - 1)).simplices p := by
  rw [mem_superlevel_iff, not_le] at hσ; rw [mem_sublevel_iff]
  have hlt := K.minTime_lt_maxTime σ; omega
/-- Simplex-level complement inclusion (`eq:sup-sub`): `σ ∉ K_x^{n+1} → σ ∈ K_{-1}^x`. -/
theorem mem_sublevel_of_not_mem_superlevel (x : ℤ) {p : ℕ} {σ : K.Simplex p}
    (hσ : σ ∉ (K.superlevel x).simplices p) : σ ∈ (K.sublevel x).simplices p :=
  K.sublevel_mono (by omega) p (K.mem_sublevel_sub_one_of_not_mem_superlevel x hσ)
/-- Chain-level complement inclusion (`eq:sup-sub`): `α ⊆ K - K_x^{n+1} → α ⊆ K_{-1}^x`. -/
theorem mem_sublevel_chains_of_disjoint_superlevel (x : ℤ) (p : ℕ) {α : K.Chain R p}
    (hα : ∀ σ ∈ α.support, σ ∉ (K.superlevel x).simplices p) :
    α ∈ Finsupp.supported R R ((K.sublevel x).simplices p) :=
  (Finsupp.mem_supported R α).mpr fun σ hσ ↦ K.mem_sublevel_of_not_mem_superlevel x (hα σ hσ)

/-- Graded chain subcomplex associated to `K.atTime t`. -/
def atTimeChains (t : ℤ) : ChainSubcomplex (SemiSimplicialSet.chainComplex K.complex R) :=
  (K.atTime t).chainSubcomplex R
/-- Degree-`p` level of `K.atTimeChains R t`. -/
@[simp] theorem atTimeChains_level (t : ℤ) (p : ℕ) :
    (K.atTimeChains R t).level p = Finsupp.supported R R ((K.atTime t).simplices p) := by
  rw [atTimeChains, SemiSimplicialSet.Subcomplex.chainSubcomplex_level]
/-- Graded chain subcomplex associated to `K_{-1}^i`. -/
def sublevelChains (i : ℤ) : ChainSubcomplex (SemiSimplicialSet.chainComplex K.complex R) :=
  (K.sublevel i).chainSubcomplex R
/-- Degree-`p` level of `K.sublevelChains R i`. -/
@[simp] theorem sublevelChains_level (i : ℤ) (p : ℕ) :
    (K.sublevelChains R i).level p = Finsupp.supported R R ((K.sublevel i).simplices p) := by
  rw [sublevelChains, SemiSimplicialSet.Subcomplex.chainSubcomplex_level]
/-- Graded chain subcomplex associated to `K_j^{n+1}`. -/
def superlevelChains (j : ℤ) : ChainSubcomplex (SemiSimplicialSet.chainComplex K.complex R) :=
  (K.superlevel j).chainSubcomplex R
/-- Degree-`p` level of `K.superlevelChains R j`. -/
@[simp] theorem superlevelChains_level (j : ℤ) (p : ℕ) :
    (K.superlevelChains R j).level p = Finsupp.supported R R ((K.superlevel j).simplices p) := by
  rw [superlevelChains, SemiSimplicialSet.Subcomplex.chainSubcomplex_level]
/-- Graded chain subcomplex associated to `K[b, d]`. -/
def intervalChains (b d : ℤ) : ChainSubcomplex (SemiSimplicialSet.chainComplex K.complex R) :=
  (K.intervalSubcomplex b d).chainSubcomplex R
/-- Degree-`p` level of `K.intervalChains R b d`. -/
@[simp] theorem intervalChains_level (b d : ℤ) (p : ℕ) :
    (K.intervalChains R b d).level p =
      Finsupp.supported R R ((K.intervalSubcomplex b d).simplices p) := by
  rw [intervalChains, SemiSimplicialSet.Subcomplex.chainSubcomplex_level]

/-- Relative `p`-cycle in `K(b, d] = (K_{-1}^d, K_{-1}^b)`. -/
def IsBaseRelCycleOC (b d : ℤ) (p : ℕ) (z : K.Chain R p) : Prop :=
  ChainSubcomplex.IsRelCycle (K.sublevelChains R d) (K.sublevelChains R b) p z
/-- Characterization of `IsBaseRelCycleOC`. -/
@[simp, grind =] theorem isBaseRelCycleOC_iff (b d : ℤ) (p : ℕ) (z : K.Chain R p) :
    K.IsBaseRelCycleOC R b d p z ↔
      ChainSubcomplex.IsRelCycle (K.sublevelChains R d) (K.sublevelChains R b) p z := by
  rw [IsBaseRelCycleOC]
/-- Relative `p`-cycle in `K[b, d) = (K_b^{n+1}, K_d^{n+1})`. -/
def IsBaseRelCycleCO (b d : ℤ) (p : ℕ) (z : K.Chain R p) : Prop :=
  ChainSubcomplex.IsRelCycle (K.superlevelChains R b) (K.superlevelChains R d) p z
/-- Characterization of `IsBaseRelCycleCO`. -/
@[simp, grind =] theorem isBaseRelCycleCO_iff (b d : ℤ) (p : ℕ) (z : K.Chain R p) :
    K.IsBaseRelCycleCO R b d p z ↔
      ChainSubcomplex.IsRelCycle (K.superlevelChains R b) (K.superlevelChains R d) p z := by
  rw [IsBaseRelCycleCO]
/-- Relative `p`-cycle in `K[b, d] = (K[b, d], ⊥)`. -/
def IsBaseRelCycleCC (b d : ℤ) (p : ℕ) (z : K.Chain R p) : Prop :=
  ChainSubcomplex.IsRelCycle (K.intervalChains R b d) ⊥ p z
/-- Characterization of `IsBaseRelCycleCC`. -/
@[simp, grind =] theorem isBaseRelCycleCC_iff (b d : ℤ) (p : ℕ) (z : K.Chain R p) :
    K.IsBaseRelCycleCC R b d p z ↔
      ChainSubcomplex.IsRelCycle (K.intervalChains R b d) ⊥ p z := by rw [IsBaseRelCycleCC]
/-- Relative `p`-cycle in `K(b, d) = (⊤, K_{-1}^b ⊔ K_d^{n+1})`. -/
def IsBaseRelCycleOO (b d : ℤ) (p : ℕ) (z : K.Chain R p) : Prop :=
  ChainSubcomplex.IsRelCycle ⊤ (K.sublevelChains R b ⊔ K.superlevelChains R d) p z
/-- Characterization of `IsBaseRelCycleOO`. -/
@[simp, grind =] theorem isBaseRelCycleOO_iff (b d : ℤ) (p : ℕ) (z : K.Chain R p) :
    K.IsBaseRelCycleOO R b d p z ↔
      ChainSubcomplex.IsRelCycle ⊤ (K.sublevelChains R b ⊔ K.superlevelChains R d) p z := by
  rw [IsBaseRelCycleOO]

end
end ZigzagDeltaComplex

/-! ### 2. Prism Cell Complex `K̄` (`eq:prism`) and Chain Complex -/

/-- A `p`-cell of the prism complex `K̄` (`eq:prism`): either a vertical cell `σ × t` with
`t ∈ T(σ)` or a horizontal cell `σ × [k, k + 1]` with `[k, k + 1] ⊆ T(σ)`. -/
inductive PrismCell (K : ZigzagDeltaComplex.{u}) : ℕ → Type u where
  /-- Vertical `p`-cell `σ × t` at integer time `t ∈ T(σ)`. -/
  | vert {p : ℕ} (σ : K.Simplex p) (t : ℤ) (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
      PrismCell K p
  /-- Horizontal `(q + 1)`-cell `σ × [k, k + 1]` over `[k, k + 1] ⊆ T(σ)`. -/
  | horiz {q : ℕ} (σ : K.Simplex q) (k : ℤ) (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
      PrismCell K (q + 1)

namespace PrismCell
/-- Minimum time coordinate of a prism cell. -/
def timeMin {K : ZigzagDeltaComplex.{u}} {p : ℕ} : PrismCell K p → ℤ
  | .vert _ t _ _ => t
  | .horiz _ k _ _ => k
/-- Maximum time coordinate of a prism cell. -/
def timeMax {K : ZigzagDeltaComplex.{u}} {p : ℕ} : PrismCell K p → ℤ
  | .vert _ t _ _ => t | .horiz _ k _ _ => k + 1
/-- `timeMin` on a vertical cell. -/
@[simp] theorem timeMin_vert {K : ZigzagDeltaComplex.{u}} {p : ℕ} (σ : K.Simplex p) (t : ℤ)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
    (PrismCell.vert σ t hmin hmax).timeMin = t := by rw [timeMin]
/-- `timeMax` on a vertical cell. -/
@[simp] theorem timeMax_vert {K : ZigzagDeltaComplex.{u}} {p : ℕ} (σ : K.Simplex p) (t : ℤ)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
    (PrismCell.vert σ t hmin hmax).timeMax = t := by rw [timeMax]
/-- `timeMin` on a horizontal cell. -/
@[simp] theorem timeMin_horiz {K : ZigzagDeltaComplex.{u}} {q : ℕ} (σ : K.Simplex q) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    (PrismCell.horiz σ k hmin hmax).timeMin = k := by rw [timeMin]
/-- `timeMax` on a horizontal cell. -/
@[simp] theorem timeMax_horiz {K : ZigzagDeltaComplex.{u}} {q : ℕ} (σ : K.Simplex q) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    (PrismCell.horiz σ k hmin hmax).timeMax = k + 1 := by rw [timeMax]
/-- Every prism cell satisfies `timeMin c ≤ timeMax c`. -/
theorem timeMin_le_timeMax {K : ZigzagDeltaComplex.{u}} {p : ℕ} (c : PrismCell K p) :
    c.timeMin ≤ c.timeMax := by cases c <;> simp
/-- Every prism cell satisfies `0 ≤ timeMin c`. -/
theorem zero_le_timeMin {K : ZigzagDeltaComplex.{u}} {p : ℕ} (c : PrismCell K p) :
    0 ≤ c.timeMin := by
  cases c with | vert σ _ h _ | horiz σ _ h _ => exact (K.minTime_nonneg σ).trans h
/-- Every prism cell satisfies `timeMax c ≤ K.length`. -/
theorem timeMax_le_length {K : ZigzagDeltaComplex.{u}} {p : ℕ} (c : PrismCell K p) :
    c.timeMax ≤ K.length := by
  cases c with | vert σ _ _ h | horiz σ _ _ h => exact h.trans (K.maxTime_le_length σ)
end PrismCell

/-- Degree-`p` `R`-chains of the prism complex `K̄`. -/
abbrev PrismChain (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (p : ℕ) : Type (max u v) :=
  PrismCell K p →₀ R

section PrismComplex
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-- Cellular boundary of a `(p + 1)`-cell of `K̄`. -/
def prismBoundaryCell : (p : ℕ) → PrismCell K (p + 1) → PrismChain K R p
  | p, .vert σ t hmin hmax =>
      ∑ r : Fin (p + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single
        (PrismCell.vert (SemiSimplicialSet.face K.complex r σ) t
          ((K.face_minTime_le r σ).trans hmin) (hmax.trans (K.face_maxTime_ge r σ))) 1
  | 0, .horiz σ k hmin hmax =>
      Finsupp.single (PrismCell.vert σ (k + 1) (by omega) hmax) 1 -
        Finsupp.single (PrismCell.vert σ k hmin (by omega)) 1
  | q + 1, .horiz σ k hmin hmax =>
      Finsupp.single (PrismCell.vert σ (k + 1) (by omega) hmax) 1 -
        Finsupp.single (PrismCell.vert σ k hmin (by omega)) 1 -
        ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single
          (PrismCell.horiz (SemiSimplicialSet.face K.complex r σ) k
            ((K.face_minTime_le r σ).trans hmin) (hmax.trans (K.face_maxTime_ge r σ))) 1

/-- Evaluation of `prismBoundaryCell` on a vertical cell. -/
@[simp] theorem prismBoundaryCell_vert (p : ℕ) (σ : K.Simplex (p + 1)) (t : ℤ)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
    prismBoundaryCell K R p (PrismCell.vert σ t hmin hmax) =
      ∑ r : Fin (p + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single
        (PrismCell.vert (SemiSimplicialSet.face K.complex r σ) t
          ((K.face_minTime_le r σ).trans hmin) (hmax.trans (K.face_maxTime_ge r σ))) 1 := by
  rw [prismBoundaryCell]
/-- Evaluation of `prismBoundaryCell` on a `1`-dimensional horizontal cell. -/
@[simp] theorem prismBoundaryCell_horiz_zero (σ : K.Simplex 0) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    prismBoundaryCell K R 0 (PrismCell.horiz σ k hmin hmax) =
      Finsupp.single (PrismCell.vert σ (k + 1) (by omega) hmax) 1 -
        Finsupp.single (PrismCell.vert σ k hmin (by omega)) 1 := by rw [prismBoundaryCell]
/-- Evaluation of `prismBoundaryCell` on a `(q + 2)`-dimensional horizontal cell. -/
@[simp] theorem prismBoundaryCell_horiz_succ (q : ℕ) (σ : K.Simplex (q + 1)) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    prismBoundaryCell K R (q + 1) (PrismCell.horiz σ k hmin hmax) =
      Finsupp.single (PrismCell.vert σ (k + 1) (by omega) hmax) 1 -
        Finsupp.single (PrismCell.vert σ k hmin (by omega)) 1 -
        ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single
          (PrismCell.horiz (SemiSimplicialSet.face K.complex r σ) k
            ((K.face_minTime_le r σ).trans hmin) (hmax.trans (K.face_maxTime_ge r σ))) 1 := by
  rw [prismBoundaryCell]

/-- Linear boundary operator `∂_p : C_{p+1}(K̄; R) →ₗ[R] C_p(K̄; R)` on prism chains. -/
def prismBoundary (p : ℕ) : PrismChain K R (p + 1) →ₗ[R] PrismChain K R p :=
  Finsupp.linearCombination R (prismBoundaryCell K R p)
/-- Definitional unfolding of `prismBoundary`. -/
theorem prismBoundary_def (p : ℕ) : prismBoundary K R p =
    Finsupp.linearCombination R (prismBoundaryCell K R p) := by rw [prismBoundary]
/-- Action of `prismBoundary` on a basis cell `Finsupp.single c r`. -/
@[simp] theorem prismBoundary_single (p : ℕ) (c : PrismCell K (p + 1)) (r : R) :
    prismBoundary K R p (Finsupp.single c r) = r • prismBoundaryCell K R p c := by
  rw [prismBoundary_def, Finsupp.linearCombination_single]
/-- Action of `prismBoundary` on a unit basis cell `Finsupp.single c 1`. -/
theorem prismBoundary_single_one (p : ℕ) (c : PrismCell K (p + 1)) :
    prismBoundary K R p (Finsupp.single c 1) = prismBoundaryCell K R p c := by
  simp only [prismBoundary_single, one_smul]

private theorem sum_face_face_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (q : ℕ) (σ : K.Simplex (q + 2)) (P : K.Simplex q → Prop)
    (hP : ∀ (r : Fin (q + 3)) (s : Fin (q + 2)),
      P (SemiSimplicialSet.face K.complex s (SemiSimplicialSet.face K.complex r σ)))
    (f : ∀ τ : K.Simplex q, P τ → M) :
    (∑ r : Fin (q + 3), (-1 : R) ^ (r : ℕ) • ∑ s : Fin (q + 2), (-1 : R) ^ (s : ℕ) •
      f (SemiSimplicialSet.face K.complex s (SemiSimplicialSet.face K.complex r σ))
        (hP r s)) = 0 := by
  let _ := Classical.propDecidable
  let L : K.Chain R q →ₗ[R] M :=
    Finsupp.linearCombination R fun τ ↦ if h : P τ then f τ h else 0
  have hL : L (SemiSimplicialSet.boundary K.complex R q
      (SemiSimplicialSet.boundary K.complex R (q + 1) (Finsupp.single σ (1 : R)))) = 0 := by
    rw [SemiSimplicialSet.boundary_boundary_apply, map_zero]
  simp only [SemiSimplicialSet.boundary_single_one, map_sum, map_smul] at hL
  refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hL; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1
  simp only [L, Finsupp.linearCombination_single, one_smul]
  exact (dite_eq_left_iff.mpr fun h ↦ absurd (hP r s) h).symm

/-- Vanishing of consecutive prism boundary operators: `∂_p ∘ ∂_{p+1} = 0`. -/
@[simp] theorem prismBoundary_comp_prismBoundary (p : ℕ) :
    (prismBoundary K R p).comp (prismBoundary K R (p + 1)) = 0 := by
  refine Finsupp.lhom_ext fun c r ↦ ?_
  rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, LinearMap.zero_apply,
    smul_zero, LinearMap.comp_apply, prismBoundary_single_one]
  cases c with
  | vert σ t hmin hmax =>
      rw [prismBoundaryCell_vert, map_sum,
        (Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_smul, prismBoundary_single_one, prismBoundaryCell_vert]).trans
          (sum_face_face_eq_zero K R p σ (fun τ ↦ K.minTime τ ≤ t ∧ t ≤ K.maxTime τ)
            (fun r s ↦ ⟨(K.face_minTime_le s _).trans ((K.face_minTime_le r σ).trans hmin),
              (hmax.trans (K.face_maxTime_ge r σ)).trans (K.face_maxTime_ge s _)⟩)
            (fun τ hτ ↦ Finsupp.single (PrismCell.vert τ t hτ.1 hτ.2) (1 : R))),
        smul_zero]
  | horiz σ k hmin hmax =>
      cases p with
      | zero =>
          rw [prismBoundaryCell_horiz_succ, map_sub, map_sub, prismBoundary_single_one,
            prismBoundary_single_one, prismBoundaryCell_vert, prismBoundaryCell_vert, map_sum]
          simp only [map_smul, prismBoundary_single_one, prismBoundaryCell_horiz_zero, smul_sub,
            Finset.sum_sub_distrib, sub_self, smul_zero]
      | succ q =>
          rw [prismBoundaryCell_horiz_succ, map_sub, map_sub, prismBoundary_single_one,
            prismBoundary_single_one, prismBoundaryCell_vert, prismBoundaryCell_vert, map_sum]
          simp only [map_smul, prismBoundary_single_one, prismBoundaryCell_horiz_succ, smul_sub,
            Finset.sum_sub_distrib]
          rw [sum_face_face_eq_zero K R q σ (fun τ ↦ K.minTime τ ≤ k ∧ k + 1 ≤ K.maxTime τ)
              (fun s u ↦ ⟨(K.face_minTime_le u _).trans ((K.face_minTime_le s σ).trans hmin),
                (hmax.trans (K.face_maxTime_ge s σ)).trans (K.face_maxTime_ge u _)⟩)
              (fun τ hτ ↦ Finsupp.single (PrismCell.horiz τ k hτ.1 hτ.2) (1 : R)),
            smul_zero, sub_zero, sub_self]

/-- Elementwise vanishing of consecutive prism boundary operators. -/
@[simp] theorem prismBoundary_prismBoundary_apply (p : ℕ) (c : PrismChain K R (p + 2)) :
    prismBoundary K R p (prismBoundary K R (p + 1) c) = 0 := by
  change ((prismBoundary K R p).comp (prismBoundary K R (p + 1))) c = 0
  rw [prismBoundary_comp_prismBoundary]; rfl

/-- Cellular chain complex `C_•(K̄; R)` of the prism complex `K̄`. -/
@[reducible, expose]
def prismChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of R (PrismChain K R p))
    (fun p ↦ ModuleCat.ofHom (prismBoundary K R p))
    (fun p ↦ ModuleCat.hom_ext (prismBoundary_comp_prismBoundary K R p))
/-- Degree-`p` module of `prismChainComplex K R`. -/
theorem prismChainComplex_X (p : ℕ) :
    (prismChainComplex K R).X p = ModuleCat.of R (PrismChain K R p) := rfl
/-- Outgoing differential `(p + 1) ⟶ p` of `prismChainComplex K R`. -/
theorem prismChainComplex_d (p : ℕ) :
    (prismChainComplex K R).d (p + 1) p = ModuleCat.ofHom (prismBoundary K R p) :=
  ChainComplex.of_d (fun k ↦ ModuleCat.of R (PrismChain K R k))
    (fun k ↦ ModuleCat.ofHom (prismBoundary K R k)) p

end PrismComplex

/-! ### 3. Vertical and Oriented Horizontal Segment Lifts (`vertLift`, `horizSegLift`) -/

private theorem linear_eq_on_supported {α M : Type*} {R : Type v} [Ring R] [AddCommGroup M]
    [Module R M] {s : Set α} {f g : (α →₀ R) →ₗ[R] M}
    (h : ∀ c, c ∈ s → f (Finsupp.single c 1) = g (Finsupp.single c 1))
    {x : α →₀ R} (hx : x ∈ Finsupp.supported R R s) : f x = g x := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [← mul_one (x c), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h c (hx hc)]

private theorem linear_mem_on_supported {α M : Type*} {R : Type v} [Ring R] [AddCommGroup M]
    [Module R M] {s : Set α} {T : Submodule R M} {f : (α →₀ R) →ₗ[R] M}
    (h : ∀ c, c ∈ s → f (Finsupp.single c 1) ∈ T)
    {x : α →₀ R} (hx : x ∈ Finsupp.supported R R s) : f x ∈ T := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun c hc ↦ ?_
  rw [← mul_one (x c), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact Submodule.smul_mem _ _ (h c (hx hc))

private def chainHomotopyHom {R : Type*} [Ring R] {C : ChainComplex (ModuleCat R) ℕ}
    (s : ∀ p : ℕ, C.X p ⟶ C.X (p + 1)) : ∀ p q : ℕ, C.X p ⟶ C.X q
  | _, 0 => 0
  | p, q + 1 => @dite _ (p = q) (Nat.decEq p q) (fun h ↦ h ▸ s p) fun _ ↦ 0

private def chainHomotopyOfMaps {R : Type*} [Ring R] {C : ChainComplex (ModuleCat R) ℕ}
    (s : ∀ p : ℕ, C.X p ⟶ C.X (p + 1)) (f g : C ⟶ C)
    (h0 : s 0 ≫ C.d 1 0 = f.f 0 - g.f 0)
    (hsucc : ∀ q : ℕ, s (q + 1) ≫ C.d (q + 2) (q + 1) + C.d (q + 1) q ≫ s q =
      f.f (q + 1) - g.f (q + 1)) : Homotopy f g where
  hom := chainHomotopyHom s
  zero p q hrel := by
    simp only [ComplexShape.down_Rel] at hrel
    cases q with
    | zero => rfl
    | succ m => rw [chainHomotopyHom]; exact dite_eq_right_iff.mpr fun h ↦ by subst h; omega
  comm p := by
    cases p with
    | zero =>
        rw [dNext_eq_zero (chainHomotopyHom s) 0 (by simp),
          prevD_eq (chainHomotopyHom s) (by simp : (ComplexShape.down ℕ).Rel 1 0), zero_add,
          show chainHomotopyHom s 0 1 = s 0 by simp [chainHomotopyHom], h0, sub_add_cancel]
    | succ q =>
        rw [dNext_eq (chainHomotopyHom s) (by simp : (ComplexShape.down ℕ).Rel (q + 1) q),
          prevD_eq (chainHomotopyHom s) (by simp : (ComplexShape.down ℕ).Rel (q + 2) (q + 1)),
          show chainHomotopyHom s (q + 1) (q + 2) = s (q + 1) by simp [chainHomotopyHom],
          show chainHomotopyHom s q (q + 1) = s q by simp [chainHomotopyHom],
          add_comm (C.d (q + 1) q ≫ s q), ← sub_eq_iff_eq_add]
        exact (hsucc q).symm

section PrismLifts
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-- Vertical basis prism chain `σ × t` when `t ∈ T(σ)` and `0` otherwise. -/
def vertSingle {p : ℕ} (σ : K.Simplex p) (t : ℤ) : PrismChain K R p :=
  if h : K.minTime σ ≤ t ∧ t ≤ K.maxTime σ then Finsupp.single (PrismCell.vert σ t h.1 h.2) 1
  else 0
/-- Definitional unfolding of `vertSingle`. -/
theorem vertSingle_def {p : ℕ} (σ : K.Simplex p) (t : ℤ) :
    vertSingle K R σ t =
      if h : K.minTime σ ≤ t ∧ t ≤ K.maxTime σ then Finsupp.single (PrismCell.vert σ t h.1 h.2) 1
      else 0 := by rw [vertSingle]
/-- `vertSingle` when `t ∈ T(σ)`. -/
theorem vertSingle_of_aliveAt {p : ℕ} (σ : K.Simplex p) (t : ℤ)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
    vertSingle K R σ t = Finsupp.single (PrismCell.vert σ t hmin hmax) 1 := by
  rw [vertSingle_def]; split_ifs with h <;> first | rfl | exact False.elim (h ⟨hmin, hmax⟩)
/-- `vertSingle` when `t ∉ T(σ)`. -/
theorem vertSingle_of_not_aliveAt {p : ℕ} (σ : K.Simplex p) (t : ℤ) (ht : ¬ K.aliveAt σ t) :
    vertSingle K R σ t = 0 := by
  rw [ZigzagDeltaComplex.aliveAt_iff] at ht
  rw [vertSingle_def, dite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]
/-- Coordinate of `vertSingle` on a vertical cell. -/
@[simp] theorem vertSingle_apply_vert {p : ℕ} (σ τ : K.Simplex p) (t t' : ℤ)
    (hmin : K.minTime τ ≤ t') (hmax : t' ≤ K.maxTime τ) :
    vertSingle K R σ t (PrismCell.vert τ t' hmin hmax) =
      @ite R (σ = τ ∧ t = t') (Classical.propDecidable _) 1 0 := by
  by_cases h1 : σ = τ ∧ t = t'
  · rcases h1 with ⟨rfl, rfl⟩
    rw [vertSingle_of_aliveAt K R σ t hmin hmax, Finsupp.single_eq_same]
    exact (@ite_eq_left_iff R (σ = σ ∧ t = t) (Classical.propDecidable _) 1 0 |>.mpr
      fun h ↦ absurd ⟨rfl, rfl⟩ h).symm
  · rw [@ite_eq_right_iff R (σ = τ ∧ t = t') (Classical.propDecidable _) 1 0 |>.mpr
        (fun h ↦ absurd h h1), vertSingle_def]
    split_ifs with h
    · exact Finsupp.single_eq_of_ne fun heq ↦ by cases heq; exact h1 ⟨rfl, rfl⟩
    · rfl
/-- Coordinate of `vertSingle` on a horizontal cell. -/
@[simp] theorem vertSingle_apply_horiz {q : ℕ} (σ : K.Simplex (q + 1)) (t : ℤ) (τ : K.Simplex q)
    (k : ℤ) (hmin : K.minTime τ ≤ k) (hmax : k + 1 ≤ K.maxTime τ) :
    vertSingle K R σ t (PrismCell.horiz τ k hmin hmax) = 0 := by
  rw [vertSingle_def]; split_ifs
  · exact Finsupp.single_eq_of_ne (by intro h; cases h)
  · rfl

/-- Linear vertical slice lift `c ↦ c × t` sending `K.Chain R p` to `PrismChain K R p`. -/
def vertLift (t : ℤ) (p : ℕ) : K.Chain R p →ₗ[R] PrismChain K R p :=
  Finsupp.linearCombination R fun σ ↦ vertSingle K R σ t
/-- Definitional unfolding of `vertLift`. -/
theorem vertLift_def (t : ℤ) (p : ℕ) :
    vertLift K R t p = Finsupp.linearCombination R fun σ ↦ vertSingle K R σ t := by
  rw [vertLift]
/-- Action of `vertLift` on a single simplex `Finsupp.single σ r`. -/
@[simp] theorem vertLift_single (t : ℤ) (p : ℕ) (σ : K.Simplex p) (r : R) :
    vertLift K R t p (Finsupp.single σ r) = r • vertSingle K R σ t := by
  rw [vertLift_def, Finsupp.linearCombination_single]
/-- Coordinate of `vertLift` on a vertical cell. -/
@[simp] theorem vertLift_apply_vert (t t' : ℤ) (p : ℕ) (c : K.Chain R p) (τ : K.Simplex p)
    (hmin : K.minTime τ ≤ t') (hmax : t' ≤ K.maxTime τ) :
    vertLift K R t p c (PrismCell.vert τ t' hmin hmax) = if t = t' then c τ else 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]; split_ifs <;> simp
  | single σ r =>
      rw [vertLift_single, Finsupp.smul_apply, vertSingle_apply_vert, smul_eq_mul]
      by_cases htt : t = t'
      · subst htt; by_cases hστ : σ = τ <;> simp [hστ]
      · simp [htt]
/-- Coordinate of `vertLift` on a horizontal cell vanishes. -/
@[simp] theorem vertLift_apply_horiz (t : ℤ) (q : ℕ) (c : K.Chain R (q + 1)) (τ : K.Simplex q)
    (k : ℤ) (hmin : K.minTime τ ≤ k) (hmax : k + 1 ≤ K.maxTime τ) :
    vertLift K R t (q + 1) c (PrismCell.horiz τ k hmin hmax) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | single σ r => rw [vertLift_single, Finsupp.smul_apply, vertSingle_apply_horiz, smul_zero]

/-- Commutation of `prismBoundary` with `vertLift` on chains supported in `K_t`. -/
theorem prismBoundary_vertLift (t : ℤ) (p : ℕ) {c : K.Chain R (p + 1)}
    (hc : c ∈ ((K.atTime t).chainSubcomplex R).level (p + 1)) :
    prismBoundary K R p (vertLift K R t (p + 1) c) =
      vertLift K R t p (SemiSimplicialSet.boundary K.complex R p c) := by
  rw [SemiSimplicialSet.Subcomplex.chainSubcomplex_level] at hc
  refine linear_eq_on_supported (f := (prismBoundary K R p).comp (vertLift K R t (p + 1)))
    (g := (vertLift K R t p).comp (SemiSimplicialSet.boundary K.complex R p)) (fun σ hσ ↦ ?_) hc
  rw [ZigzagDeltaComplex.mem_atTime_iff] at hσ
  simp only [LinearMap.comp_apply, vertLift_single, one_smul,
    vertSingle_of_aliveAt K R σ t hσ.1 hσ.2, prismBoundary_single_one, prismBoundaryCell_vert,
    SemiSimplicialSet.boundary_single_one, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul, vertLift_single, one_smul,
      vertSingle_of_aliveAt K R (SemiSimplicialSet.face K.complex r σ) t
        ((K.face_minTime_le r σ).trans hσ.1) (hσ.2.trans (K.face_maxTime_ge r σ))]

/-- Elementary unit horizontal prism cell `σ × [k, k + 1]` when `[k, k + 1] ⊆ T(σ)` and `0`
otherwise. -/
def horizStepSingle {q : ℕ} (σ : K.Simplex q) (k : ℤ) : PrismChain K R (q + 1) :=
  if h : K.minTime σ ≤ k ∧ k + 1 ≤ K.maxTime σ then Finsupp.single (PrismCell.horiz σ k h.1 h.2) 1
  else 0
/-- Definitional unfolding of `horizStepSingle`. -/
theorem horizStepSingle_def {q : ℕ} (σ : K.Simplex q) (k : ℤ) :
    horizStepSingle K R σ k =
      if h : K.minTime σ ≤ k ∧ k + 1 ≤ K.maxTime σ then
        Finsupp.single (PrismCell.horiz σ k h.1 h.2) 1
      else 0 := by rw [horizStepSingle]
/-- `horizStepSingle` when `[k, k + 1] ⊆ T(σ)`. -/
theorem horizStepSingle_of_mem {q : ℕ} (σ : K.Simplex q) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    horizStepSingle K R σ k = Finsupp.single (PrismCell.horiz σ k hmin hmax) 1 := by
  rw [horizStepSingle_def]; split_ifs with h <;> first | rfl | exact False.elim (h ⟨hmin, hmax⟩)
/-- Coordinate of `horizStepSingle` on a vertical cell vanishes. -/
@[simp] theorem horizStepSingle_apply_vert {q : ℕ} (σ : K.Simplex q) (k : ℤ)
    (τ : K.Simplex (q + 1)) (t : ℤ) (hmin : K.minTime τ ≤ t) (hmax : t ≤ K.maxTime τ) :
    horizStepSingle K R σ k (PrismCell.vert τ t hmin hmax) = 0 := by
  rw [horizStepSingle_def]; split_ifs
  · exact Finsupp.single_eq_of_ne (by intro h; cases h)
  · rfl
/-- Coordinate of `horizStepSingle` on a horizontal cell. -/
@[simp] theorem horizStepSingle_apply_horiz {q : ℕ} (σ τ : K.Simplex q) (k k' : ℤ)
    (hmin : K.minTime τ ≤ k') (hmax : k' + 1 ≤ K.maxTime τ) :
    horizStepSingle K R σ k (PrismCell.horiz τ k' hmin hmax) =
      @ite R (σ = τ ∧ k = k') (Classical.propDecidable _) 1 0 := by
  by_cases h1 : σ = τ ∧ k = k'
  · rcases h1 with ⟨rfl, rfl⟩
    rw [horizStepSingle_of_mem K R σ k hmin hmax, Finsupp.single_eq_same]
    exact (@ite_eq_left_iff R (σ = σ ∧ k = k) (Classical.propDecidable _) 1 0 |>.mpr
      fun h ↦ absurd ⟨rfl, rfl⟩ h).symm
  · rw [@ite_eq_right_iff R (σ = τ ∧ k = k') (Classical.propDecidable _) 1 0 |>.mpr
        (fun h ↦ absurd h h1), horizStepSingle_def]
    split_ifs with h
    · exact Finsupp.single_eq_of_ne fun heq ↦ by cases heq; exact h1 ⟨rfl, rfl⟩
    · rfl

/-- Oriented horizontal prism strip `σ × [i, j]` (`Section 4` abridged chain notation). -/
def horizSegSingle {q : ℕ} (σ : K.Simplex q) (i j : ℤ) : PrismChain K R (q + 1) :=
  if i ≤ j then ∑ k ∈ Finset.Ico i j, horizStepSingle K R σ k
  else - ∑ k ∈ Finset.Ico j i, horizStepSingle K R σ k
/-- Definitional unfolding of `horizSegSingle`. -/
theorem horizSegSingle_def {q : ℕ} (σ : K.Simplex q) (i j : ℤ) :
    horizSegSingle K R σ i j =
      if i ≤ j then ∑ k ∈ Finset.Ico i j, horizStepSingle K R σ k
      else - ∑ k ∈ Finset.Ico j i, horizStepSingle K R σ k := by rw [horizSegSingle]
/-- Degenerate segment `σ × [i, i] = 0`. -/
@[simp] theorem horizSegSingle_self {q : ℕ} (σ : K.Simplex q) (i : ℤ) :
    horizSegSingle K R σ i i = 0 := by
  rw [horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    Finset.Ico_self, Finset.sum_empty]
/-- Orientation reversal `σ × [j, i] = - (σ × [i, j])`. -/
theorem horizSegSingle_swap {q : ℕ} (σ : K.Simplex q) (i j : ℤ) :
    horizSegSingle K R σ j i = - horizSegSingle K R σ i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [horizSegSingle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hij)),
      horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hij.le h)]
  · simp
  · rw [horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hji.le h),
      horizSegSingle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hji)), neg_neg]
/-- Coordinate of `horizSegSingle` on a vertical cell vanishes. -/
@[simp] theorem horizSegSingle_apply_vert {q : ℕ} (σ : K.Simplex q) (i j : ℤ)
    (τ : K.Simplex (q + 1)) (t : ℤ) (hmin : K.minTime τ ≤ t) (hmax : t ≤ K.maxTime τ) :
    horizSegSingle K R σ i j (PrismCell.vert τ t hmin hmax) = 0 := by
  have hsum : ∀ a b : ℤ,
      (∑ m ∈ Finset.Ico a b, horizStepSingle K R σ m) (PrismCell.vert τ t hmin hmax) = 0 :=
    fun a b ↦ (map_sum (Finsupp.lapply (R := R) (PrismCell.vert τ t hmin hmax)) _ _).trans (by simp)
  rw [horizSegSingle_def]; split_ifs <;> simp [hsum]
/-- Coordinate of `horizSegSingle` on a horizontal cell. -/
@[simp] theorem horizSegSingle_apply_horiz {q : ℕ} (σ τ : K.Simplex q) (i j k : ℤ)
    (hmin : K.minTime τ ≤ k) (hmax : k + 1 ≤ K.maxTime τ) :
    horizSegSingle K R σ i j (PrismCell.horiz τ k hmin hmax) =
      @ite R (σ = τ) (Classical.propDecidable _)
        (if i ≤ k ∧ k < j then 1 else if j ≤ k ∧ k < i then -1 else 0) 0 := by
  classical
  have hsum : ∀ a b : ℤ,
      (∑ m ∈ Finset.Ico a b, horizStepSingle K R σ m) (PrismCell.horiz τ k hmin hmax) =
        ∑ m ∈ Finset.Ico a b, horizStepSingle K R σ m (PrismCell.horiz τ k hmin hmax) :=
    fun a b ↦ map_sum (Finsupp.lapply (R := R) (PrismCell.horiz τ k hmin hmax)) _ _
  by_cases hστ : σ = τ
  · subst hστ
    rw [(@ite_eq_left_iff R (σ = σ) (Classical.propDecidable _) _ 0).mpr fun h ↦ absurd rfl h,
      horizSegSingle_def]
    by_cases hij : i ≤ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, hsum]
      by_cases h1 : i ≤ k ∧ k < j
      · simp [h1, Finset.mem_Ico]
      · have h2 : ¬(j ≤ k ∧ k < i) := by omega
        simp [h1, h2, Finset.mem_Ico]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, Finsupp.neg_apply, hsum]
      have h1 : ¬(i ≤ k ∧ k < j) := by omega
      by_cases h2 : j ≤ k ∧ k < i <;> simp [h1, h2, Finset.mem_Ico]
  · rw [(@ite_eq_right_iff R (σ = τ) (Classical.propDecidable _) _ 0).mpr (fun h ↦ absurd h hστ),
      horizSegSingle_def]
    split_ifs <;> simp [hsum, hστ]
/-- Unit-step horizontal segment `σ × [k, k + 1] = horizStepSingle K R σ k`. -/
@[simp] theorem horizSegSingle_succ {q : ℕ} (σ : K.Simplex q) (k : ℤ) :
    horizSegSingle K R σ k (k + 1) = horizStepSingle K R σ k := by
  have hico : Finset.Ico k (k + 1) = {k} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ by omega), hico, Finset.sum_singleton]

private theorem horizSegSingle_add_of_le {q : ℕ} (σ : K.Simplex q) {i m j : ℤ}
    (him : i ≤ m) (hmj : m ≤ j) :
    horizSegSingle K R σ i m + horizSegSingle K R σ m j = horizSegSingle K R σ i j := by
  rw [horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd him h),
    horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmj h),
    horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd (him.trans hmj) h),
    ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive i m j),
    Finset.Ico_union_Ico_eq_Ico him hmj]
/-- Oriented segment additivity `σ × [i, m] + σ × [m, j] = σ × [i, j]` for all `i, m, j : ℤ`. -/
theorem horizSegSingle_add_horizSegSingle {q : ℕ} (σ : K.Simplex q) (i m j : ℤ) :
    horizSegSingle K R σ i m + horizSegSingle K R σ m j = horizSegSingle K R σ i j := by
  by_cases him : i ≤ m <;> by_cases hmj : m ≤ j
  · exact horizSegSingle_add_of_le K R σ him hmj
  · by_cases hij : i ≤ j
    · rw [horizSegSingle_swap K R σ j m, ← horizSegSingle_add_of_le K R σ hij (by omega : j ≤ m)]
      abel
    · rw [horizSegSingle_swap K R σ j i, horizSegSingle_swap K R σ j m,
        ← horizSegSingle_add_of_le K R σ (by omega : j ≤ i) him]; abel
  · by_cases hij : i ≤ j
    · rw [horizSegSingle_swap K R σ m i, ← horizSegSingle_add_of_le K R σ (by omega : m ≤ i) hij]
      abel
    · rw [horizSegSingle_swap K R σ m i, horizSegSingle_swap K R σ j i,
        ← horizSegSingle_add_of_le K R σ hmj (by omega : j ≤ i)]; abel
  · rw [horizSegSingle_swap K R σ m i, horizSegSingle_swap K R σ j m,
      horizSegSingle_swap K R σ j i, ← neg_add, add_comm (horizSegSingle K R σ m i),
      horizSegSingle_add_of_le K R σ (by omega : j ≤ m) (by omega : m ≤ i)]

/-- Linear oriented horizontal strip lift `c ↦ c × [i, j]` sending `K.Chain R q` to
`PrismChain K R (q + 1)`. -/
def horizSegLift (i j : ℤ) (q : ℕ) : K.Chain R q →ₗ[R] PrismChain K R (q + 1) :=
  Finsupp.linearCombination R fun σ ↦ horizSegSingle K R σ i j
/-- Definitional unfolding of `horizSegLift`. -/
theorem horizSegLift_def (i j : ℤ) (q : ℕ) :
    horizSegLift K R i j q = Finsupp.linearCombination R fun σ ↦ horizSegSingle K R σ i j := by
  rw [horizSegLift]
/-- Action of `horizSegLift` on a single simplex `Finsupp.single σ r`. -/
@[simp] theorem horizSegLift_single (i j : ℤ) (q : ℕ) (σ : K.Simplex q) (r : R) :
    horizSegLift K R i j q (Finsupp.single σ r) = r • horizSegSingle K R σ i j := by
  rw [horizSegLift_def, Finsupp.linearCombination_single]
/-- Degenerate horizontal segment lift `c × [i, i] = 0`. -/
@[simp] theorem horizSegLift_self (i : ℤ) (q : ℕ) : horizSegLift K R i i q = 0 :=
  Finsupp.lhom_ext fun σ r ↦ by simp
/-- Orientation reversal for `horizSegLift`: `c × [j, i] = - (c × [i, j])`. -/
theorem horizSegLift_swap (i j : ℤ) (q : ℕ) (c : K.Chain R q) :
    horizSegLift K R j i q c = - horizSegLift K R i j q c :=
  LinearMap.congr_fun (Finsupp.lhom_ext fun σ r ↦ by
    rw [horizSegLift_single, LinearMap.neg_apply, horizSegLift_single, horizSegSingle_swap,
      smul_neg] : horizSegLift K R j i q = -horizSegLift K R i j q) c
/-- Coordinate of `horizSegLift` on a vertical cell vanishes. -/
@[simp] theorem horizSegLift_apply_vert (i j : ℤ) (q : ℕ) (c : K.Chain R q)
    (τ : K.Simplex (q + 1)) (t : ℤ) (hmin : K.minTime τ ≤ t) (hmax : t ≤ K.maxTime τ) :
    horizSegLift K R i j q c (PrismCell.vert τ t hmin hmax) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | single σ r => rw [horizSegLift_single, Finsupp.smul_apply, horizSegSingle_apply_vert, smul_zero]
/-- Coordinate of `horizSegLift` on a horizontal cell. -/
@[simp] theorem horizSegLift_apply_horiz (i j : ℤ) (q : ℕ) (c : K.Chain R q)
    (τ : K.Simplex q) (k : ℤ) (hmin : K.minTime τ ≤ k) (hmax : k + 1 ≤ K.maxTime τ) :
    horizSegLift K R i j q c (PrismCell.horiz τ k hmin hmax) =
      if i ≤ k ∧ k < j then c τ else if j ≤ k ∧ k < i then - c τ else 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]; split_ifs <;> abel
  | single σ r =>
      rw [horizSegLift_single, Finsupp.smul_apply, horizSegSingle_apply_horiz, smul_eq_mul]
      by_cases hστ : σ = τ
      · subst hστ; simp only [Finsupp.single_eq_same]; split_ifs <;> simp
      · simp [hστ]
/-- Oriented segment additivity for `horizSegLift`: `c × [i, m] + c × [m, j] = c × [i, j]`. -/
theorem horizSegLift_add_horizSegLift (i m j : ℤ) (q : ℕ) (c : K.Chain R q) :
    horizSegLift K R i m q c + horizSegLift K R m j q c = horizSegLift K R i j q c :=
  LinearMap.congr_fun (Finsupp.lhom_ext fun σ r ↦ by
    simp [← smul_add, horizSegSingle_add_horizSegSingle] :
    horizSegLift K R i m q + horizSegLift K R m j q = horizSegLift K R i j q) c

/-- Boundary of a unit horizontal cell `σ × [k, k + 1]` in dimension `0`. -/
theorem prismBoundary_horizStepSingle_zero (σ : K.Simplex 0) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    prismBoundary K R 0 (horizStepSingle K R σ k) =
      vertSingle K R σ (k + 1) - vertSingle K R σ k := by
  rw [horizStepSingle_of_mem K R σ k hmin hmax, prismBoundary_single_one,
    prismBoundaryCell_horiz_zero, vertSingle_of_aliveAt K R σ (k + 1) (by omega) hmax,
    vertSingle_of_aliveAt K R σ k hmin (by omega)]
/-- Boundary of a unit horizontal cell `σ × [k, k + 1]` in dimension `q + 1`. -/
theorem prismBoundary_horizStepSingle_succ (q : ℕ) (σ : K.Simplex (q + 1)) (k : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) :
    prismBoundary K R (q + 1) (horizStepSingle K R σ k) =
      vertSingle K R σ (k + 1) - vertSingle K R σ k -
        horizSegLift K R k (k + 1) q
          (SemiSimplicialSet.boundary K.complex R q (Finsupp.single σ 1)) := by
  rw [horizStepSingle_of_mem K R σ k hmin hmax, prismBoundary_single_one,
    prismBoundaryCell_horiz_succ, vertSingle_of_aliveAt K R σ (k + 1) (by omega) hmax,
    vertSingle_of_aliveAt K R σ k hmin (by omega),
    SemiSimplicialSet.boundary_single_one, map_sum]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul, horizSegLift_single, horizSegSingle_succ, one_smul,
      horizStepSingle_of_mem K R (SemiSimplicialSet.face K.complex r σ) k
        ((K.face_minTime_le r σ).trans hmin) (hmax.trans (K.face_maxTime_ge r σ))]

private theorem sum_Ico_vertSingle_sub {p : ℕ} (σ : K.Simplex p) {i j : ℤ} (hij : i ≤ j) :
    (∑ k ∈ Finset.Ico i j, (vertSingle K R σ (k + 1) - vertSingle K R σ k)) =
      vertSingle K R σ j - vertSingle K R σ i := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have hterm : (∑ x ∈ Finset.range (j - i).toNat,
      (vertSingle K R σ (i + (x : ℤ) + 1) - vertSingle K R σ (i + (x : ℤ)))) =
      ∑ x ∈ Finset.range (j - i).toNat,
        (vertSingle K R σ (i + ((x + 1 : ℕ) : ℤ)) - vertSingle K R σ (i + (x : ℤ))) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [show i + (x : ℤ) + 1 = i + ((x + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [hterm, Finset.sum_range_sub (fun n : ℕ ↦ vertSingle K R σ (i + (n : ℤ))) (j - i).toNat,
    show i + ((j - i).toNat : ℤ) = j by omega, show i + ((0 : ℕ) : ℤ) = i by omega]

private theorem prismBoundary_horizSegSingle_zero_of_le (σ : K.Simplex 0) {i j : ℤ} (hij : i ≤ j)
    (hmin : K.minTime σ ≤ i) (hmax : j ≤ K.maxTime σ) :
    prismBoundary K R 0 (horizSegSingle K R σ i j) = vertSingle K R σ j - vertSingle K R σ i := by
  rw [horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hij h), map_sum,
    Finset.sum_congr rfl fun k hk ↦ prismBoundary_horizStepSingle_zero K R σ k
      (by rw [Finset.mem_Ico] at hk; omega) (by rw [Finset.mem_Ico] at hk; omega),
    sum_Ico_vertSingle_sub K R σ hij]
/-- Boundary of a `1`-dimensional horizontal strip `σ × [i, j]` (`[min i j, max i j] ⊆ T(σ)`). -/
theorem prismBoundary_horizSegSingle_zero (σ : K.Simplex 0) (i j : ℤ)
    (hmin : K.minTime σ ≤ min i j) (hmax : max i j ≤ K.maxTime σ) :
    prismBoundary K R 0 (horizSegSingle K R σ i j) = vertSingle K R σ j - vertSingle K R σ i := by
  by_cases hij : i ≤ j
  · exact prismBoundary_horizSegSingle_zero_of_le K R σ hij (by omega) (by omega)
  · rw [horizSegSingle_swap K R σ j i, map_neg,
      prismBoundary_horizSegSingle_zero_of_le K R σ (by omega) (by omega) (by omega), neg_sub]

private theorem prismBoundary_horizSegSingle_succ_of_le (q : ℕ) (σ : K.Simplex (q + 1)) {i j : ℤ}
    (hij : i ≤ j) (hmin : K.minTime σ ≤ i) (hmax : j ≤ K.maxTime σ) :
    prismBoundary K R (q + 1) (horizSegSingle K R σ i j) =
      vertSingle K R σ j - vertSingle K R σ i -
        horizSegLift K R i j q (SemiSimplicialSet.boundary K.complex R q (Finsupp.single σ 1)) := by
  rw [horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hij h), map_sum,
    Finset.sum_congr rfl fun k hk ↦ prismBoundary_horizStepSingle_succ K R q σ k
      (by rw [Finset.mem_Ico] at hk; omega) (by rw [Finset.mem_Ico] at hk; omega),
    Finset.sum_sub_distrib, sum_Ico_vertSingle_sub K R σ hij]; congr 1
  rw [SemiSimplicialSet.boundary_single_one]
  simp only [map_sum, map_smul, horizSegLift_single, horizSegSingle_succ, one_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← Finset.smul_sum, horizSegSingle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
/-- Boundary of a `(q + 2)`-dimensional horizontal strip `σ × [i, j]`
(`[min i j, max i j] ⊆ T(σ)`): `∂(σ × [i, j]) = σ × j - σ × i - (∂σ) × [i, j]`. -/
theorem prismBoundary_horizSegSingle_succ (q : ℕ) (σ : K.Simplex (q + 1)) (i j : ℤ)
    (hmin : K.minTime σ ≤ min i j) (hmax : max i j ≤ K.maxTime σ) :
    prismBoundary K R (q + 1) (horizSegSingle K R σ i j) =
      vertSingle K R σ j - vertSingle K R σ i -
        horizSegLift K R i j q (SemiSimplicialSet.boundary K.complex R q (Finsupp.single σ 1)) := by
  by_cases hij : i ≤ j
  · exact prismBoundary_horizSegSingle_succ_of_le K R q σ hij (by omega) (by omega)
  · rw [horizSegSingle_swap K R σ j i, map_neg,
      prismBoundary_horizSegSingle_succ_of_le K R q σ (by omega) (by omega) (by omega),
      horizSegLift_swap K R j i q]; abel

/-- Linear boundary formula for `0`-chains lifted along `[i, j]`:
`∂(c × [i, j]) = c × j - c × i`. -/
theorem prismBoundary_horizSegLift_zero (i j : ℤ) {c : K.Chain R 0}
    (hc : ∀ σ ∈ c.support, K.minTime σ ≤ min i j ∧ max i j ≤ K.maxTime σ) :
    prismBoundary K R 0 (horizSegLift K R i j 0 c) = vertLift K R j 0 c - vertLift K R i 0 c :=
  linear_eq_on_supported (s := {σ | K.minTime σ ≤ min i j ∧ max i j ≤ K.maxTime σ})
    (f := (prismBoundary K R 0).comp (horizSegLift K R i j 0))
    (g := vertLift K R j 0 - vertLift K R i 0)
    (fun σ hσ ↦ by simpa using prismBoundary_horizSegSingle_zero K R σ i j hσ.1 hσ.2)
    ((Finsupp.mem_supported R c).mpr hc)
/-- Linear boundary formula for `(q + 1)`-chains lifted along `[i, j]`:
`∂(c × [i, j]) = c × j - c × i - (∂c) × [i, j]`. -/
theorem prismBoundary_horizSegLift_succ (i j : ℤ) (q : ℕ) {c : K.Chain R (q + 1)}
    (hc : ∀ σ ∈ c.support, K.minTime σ ≤ min i j ∧ max i j ≤ K.maxTime σ) :
    prismBoundary K R (q + 1) (horizSegLift K R i j (q + 1) c) =
      vertLift K R j (q + 1) c - vertLift K R i (q + 1) c -
        horizSegLift K R i j q (SemiSimplicialSet.boundary K.complex R q c) :=
  linear_eq_on_supported (s := {σ | K.minTime σ ≤ min i j ∧ max i j ≤ K.maxTime σ})
    (f := (prismBoundary K R (q + 1)).comp (horizSegLift K R i j (q + 1)))
    (g := vertLift K R j (q + 1) - vertLift K R i (q + 1) -
      (horizSegLift K R i j q).comp (SemiSimplicialSet.boundary K.complex R q))
    (fun σ hσ ↦ by simpa using prismBoundary_horizSegSingle_succ K R q σ i j hσ.1 hσ.2)
    ((Finsupp.mem_supported R c).mpr hc)
/-- Boundary of a `(q + 1)`-cycle lifted along `[i, j]`: when `∂c = 0`,
`∂(c × [i, j]) = c × j - c × i`. -/
theorem prismBoundary_horizSegLift_succ_of_boundary_eq_zero (i j : ℤ) (q : ℕ)
    {c : K.Chain R (q + 1)} (hc : ∀ σ ∈ c.support, K.minTime σ ≤ min i j ∧ max i j ≤ K.maxTime σ)
    (hcyc : SemiSimplicialSet.boundary K.complex R q c = 0) :
    prismBoundary K R (q + 1) (horizSegLift K R i j (q + 1) c) =
      vertLift K R j (q + 1) c - vertLift K R i (q + 1) c := by
  rw [prismBoundary_horizSegLift_succ K R i j q hc, hcyc, map_zero, sub_zero]

/-! ### 4. Prism Interlevel Subcomplexes, Four Quadrants, and Zigzag Homology Isomorphisms -/

private theorem horiz_boundary_mem_supported (i j : ℤ) {q : ℕ} (c : PrismCell K (q + 1))
    (hc : i ≤ c.timeMin ∧ c.timeMax ≤ j) :
    prismBoundary K R q (Finsupp.single c 1) ∈
      Finsupp.supported R R {d : PrismCell K q | i ≤ d.timeMin ∧ d.timeMax ≤ j} := by
  obtain ⟨hmin, hmax⟩ := hc
  rw [prismBoundary_single_one]
  cases c with
  | vert σ t _ _ =>
      rw [prismBoundaryCell_vert]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (Finsupp.single_mem_supported R 1 (by simpa using ⟨hmin, hmax⟩))
  | horiz σ k _ _ =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax
      cases q with
      | zero => rw [prismBoundaryCell_horiz_zero]
                exact sub_mem (Finsupp.single_mem_supported R 1 (by simp; omega))
                  (Finsupp.single_mem_supported R 1 (by simp; omega))
      | succ m => rw [prismBoundaryCell_horiz_succ]
                  exact sub_mem (sub_mem (Finsupp.single_mem_supported R 1 (by simp; omega))
                    (Finsupp.single_mem_supported R 1 (by simp; omega)))
                    (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
                      (Finsupp.single_mem_supported R 1 (by simpa using ⟨hmin, hmax⟩)))

/-- Integer interlevel subcomplex `K̄_i^j = {σ × T ∈ K̄ | T ⊆ [i, j]}` (`Section 3`). -/
def prismInterlevel (i j : ℤ) : ChainSubcomplex (prismChainComplex K R) where
  level p := Finsupp.supported R R {c : PrismCell K p | i ≤ c.timeMin ∧ c.timeMax ≤ j}
  d_mem p {_} hx := by
    rw [prismChainComplex_d]
    exact linear_mem_on_supported (f := prismBoundary K R p)
      (fun c hc ↦ horiz_boundary_mem_supported K R i j c hc) hx
/-- Degree-`p` level of `prismInterlevel K R i j`. -/
@[simp] theorem prismInterlevel_level (i j : ℤ) (p : ℕ) :
    (prismInterlevel K R i j).level p =
      Finsupp.supported R R {c : PrismCell K p | i ≤ c.timeMin ∧ c.timeMax ≤ j} := by
  rw [prismInterlevel]
/-- Monotonicity of `prismInterlevel` in `[i, j]`. -/
theorem prismInterlevel_mono {i₁ i₂ j₁ j₂ : ℤ} (hi : i₂ ≤ i₁) (hj : j₁ ≤ j₂) :
    prismInterlevel K R i₁ j₁ ≤ prismInterlevel K R i₂ j₂ := fun p ↦ by
  rw [prismInterlevel_level, prismInterlevel_level]
  exact Finsupp.supported_mono fun _ hc ↦ ⟨hi.trans hc.1, hc.2.trans hj⟩
/-- When `i ≤ 0` and `K.length ≤ j`, `K̄_i^j = ⊤`. -/
theorem prismInterlevel_eq_top {i j : ℤ} (hi : i ≤ 0) (hj : (K.length : ℤ) ≤ j) :
    prismInterlevel K R i j = ⊤ := by
  ext p x; simp only [prismInterlevel_level, Finsupp.mem_supported, ChainSubcomplex.level_top,
    Submodule.mem_top, iff_true]
  exact fun c _ ↦ ⟨hi.trans c.zero_le_timeMin, c.timeMax_le_length.trans hj⟩
/-- Full prism subcomplex `K̄_{-1}^{n+1} = ⊤`. -/
@[simp] theorem prismInterlevel_neg_one_length_add_one :
    prismInterlevel K R (-1) ((K.length : ℤ) + 1) = ⊤ :=
  prismInterlevel_eq_top K R (by omega) (by omega)
/-- When `j < i`, `K̄_i^j = ⊥`. -/
theorem prismInterlevel_eq_bot_of_gt {i j : ℤ} (hij : j < i) : prismInterlevel K R i j = ⊥ := by
  ext p x; simp only [prismInterlevel_level, Finsupp.mem_supported, ChainSubcomplex.level_bot,
    Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; simp⟩
  ext c; by_contra hc; obtain ⟨h1, h2⟩ := hx (Finsupp.mem_support_iff.mpr hc)
  have h3 := c.timeMin_le_timeMax; omega

/-- `vertLift K R t p c` lies in `K̄_b^d` whenever `b ≤ t ≤ d`. -/
theorem vertLift_mem_prismInterlevel {b t d : ℤ} (hbt : b ≤ t) (htd : t ≤ d) (p : ℕ)
    (c : K.Chain R p) : vertLift K R t p c ∈ (prismInterlevel K R b d).level p := by
  rw [prismInterlevel_level, vertLift_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  rw [vertSingle_def]; split_ifs
  · exact Finsupp.single_mem_supported R 1 (by simp [hbt, htd])
  · exact zero_mem _
/-- `horizSegLift K R i j q c` lies in `K̄_b^d` whenever `b ≤ min i j` and `max i j ≤ d`. -/
theorem horizSegLift_mem_prismInterlevel {b i j d : ℤ} (hbi : b ≤ i) (hid : i ≤ d)
    (hbj : b ≤ j) (hjd : j ≤ d) (q : ℕ) (c : K.Chain R q) :
    horizSegLift K R i j q c ∈ (prismInterlevel K R b d).level (q + 1) := by
  rw [prismInterlevel_level, horizSegLift_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  have hico : ∀ a b' : ℤ, b ≤ a → b' ≤ d →
      (∑ k ∈ Finset.Ico a b', horizStepSingle K R σ k) ∈
        Finsupp.supported R R {c : PrismCell K (q + 1) | b ≤ c.timeMin ∧ c.timeMax ≤ d} :=
    fun a b' ha hb' ↦ Submodule.sum_mem _ fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [horizStepSingle_def]; split_ifs
      · exact Finsupp.single_mem_supported R 1 (by simp; omega)
      · exact zero_mem _
  rw [horizSegSingle_def]; split_ifs
  · exact hico i j hbi hjd
  · exact neg_mem (hico j i hbj hid)

/-- Degree-`p` closed-closed prism homology `H_p(K̄[b, d]) = H_p(K̄_b^d, ⊥)`. -/
abbrev prismHomologyCC (b d : ℤ) (p : ℕ) : ModuleCat.{max u v} R :=
  ChainSubcomplex.relHomology (prismInterlevel K R b d) ⊥ bot_le p
/-- Degree-`p` open-closed prism homology `H_p(K̄(b, d]) = H_p(K̄_{-1}^d, K̄_{-1}^b)` (`b ≤ d`). -/
abbrev prismHomologyOC (b d : ℤ) (hbd : b ≤ d) (p : ℕ) : ModuleCat.{max u v} R :=
  ChainSubcomplex.relHomology (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b)
    (prismInterlevel_mono K R le_rfl hbd) p
/-- Degree-`p` closed-open prism homology
`H_p(K̄[b, d)) = H_p(K̄_b^{n+1}, K̄_d^{n+1})` (`b ≤ d`). -/
abbrev prismHomologyCO (b d : ℤ) (hbd : b ≤ d) (p : ℕ) : ModuleCat.{max u v} R :=
  ChainSubcomplex.relHomology (prismInterlevel K R b ((K.length : ℤ) + 1))
    (prismInterlevel K R d ((K.length : ℤ) + 1)) (prismInterlevel_mono K R hbd le_rfl) p
/-- Degree-`p` open-open prism homology `H_p(K̄(b, d)) = H_p(⊤, K̄_{-1}^b ⊔ K̄_d^{n+1})`. -/
abbrev prismHomologyOO (b d : ℤ) (p : ℕ) : ModuleCat.{max u v} R :=
  ChainSubcomplex.relHomology ⊤
    (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) le_top p

private def prismSliceProjCell (t : ℤ) : {p : ℕ} → PrismCell K p → K.Chain R p
  | _, .vert σ t' _ _ => if t' = t then Finsupp.single σ 1 else 0
  | _, .horiz _ _ _ _ => 0
private def prismSliceProj (t : ℤ) (p : ℕ) : PrismChain K R p →ₗ[R] K.Chain R p :=
  Finsupp.linearCombination R (prismSliceProjCell K R t)
private theorem prismSliceProj_mem_atTime (t : ℤ) (p : ℕ) {x : PrismChain K R p}
    (hx : x ∈ (prismInterlevel K R t t).level p) :
    prismSliceProj K R t p x ∈ ((K.atTime t).chainSubcomplex R).level p := by
  rw [SemiSimplicialSet.Subcomplex.chainSubcomplex_level]; rw [prismInterlevel_level] at hx
  refine linear_mem_on_supported (f := prismSliceProj K R t p) (fun c hc ↦ ?_) hx
  obtain ⟨hmin, hmax⟩ := hc
  rw [prismSliceProj, Finsupp.linearCombination_single, one_smul]
  cases c with
  | vert σ t' hσmin hσmax =>
      simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
      have htt : t' = t := le_antisymm hmax hmin
      subst htt; simp only [prismSliceProjCell, ↓reduceIte]
      exact Finsupp.single_mem_supported R 1
        ((ZigzagDeltaComplex.mem_atTime_iff K _ σ).2 ⟨hσmin, hσmax⟩)
  | horiz _ _ _ _ =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax; omega
private theorem prismSliceProj_vertLift (t : ℤ) (p : ℕ) {c : K.Chain R p}
    (hc : c ∈ ((K.atTime t).chainSubcomplex R).level p) :
    prismSliceProj K R t p (vertLift K R t p c) = c := by
  rw [SemiSimplicialSet.Subcomplex.chainSubcomplex_level] at hc
  refine linear_eq_on_supported (f := (prismSliceProj K R t p).comp (vertLift K R t p))
    (g := LinearMap.id) (fun σ hσ ↦ ?_) hc
  rw [ZigzagDeltaComplex.mem_atTime_iff] at hσ
  simp [prismSliceProj, prismSliceProjCell, vertSingle_of_aliveAt K R σ t hσ.1 hσ.2]
private theorem vertLift_prismSliceProj (t : ℤ) (p : ℕ) {x : PrismChain K R p}
    (hx : x ∈ (prismInterlevel K R t t).level p) :
    vertLift K R t p (prismSliceProj K R t p x) = x := by
  rw [prismInterlevel_level] at hx
  refine linear_eq_on_supported (f := (vertLift K R t p).comp (prismSliceProj K R t p))
    (g := LinearMap.id) (fun c hc ↦ ?_) hx
  obtain ⟨hmin, hmax⟩ := hc
  cases c with
  | vert σ t' hσmin hσmax =>
      simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
      have htt : t' = t := le_antisymm hmax hmin
      subst htt
      simp [prismSliceProj, prismSliceProjCell, vertSingle_of_aliveAt K R σ t' hσmin hσmax]
  | horiz _ _ _ _ =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax; omega
private def atTimePrismSliceEquiv (t : ℤ) (p : ℕ) :
    ↥(((K.atTime t).chainSubcomplex R).level p) ≃ₗ[R] ↥((prismInterlevel K R t t).level p) :=
  LinearEquiv.ofLinearMap
    (((vertLift K R t p).comp (((K.atTime t).chainSubcomplex R).level p).subtype).codRestrict _
      fun x ↦ vertLift_mem_prismInterlevel K R le_rfl le_rfl p x.1)
    (((prismSliceProj K R t p).comp ((prismInterlevel K R t t).level p).subtype).codRestrict _
      fun x ↦ prismSliceProj_mem_atTime K R t p x.2)
    (LinearMap.ext fun y ↦ Subtype.ext (vertLift_prismSliceProj K R t p y.2))
    (LinearMap.ext fun x ↦ Subtype.ext (prismSliceProj_vertLift K R t p x.2))
/-- Chain isomorphism `C_•(K_t; R) ≅ C_•(K̄[t, t]; R)` between the `t`-th slice of `K` and the
`[t, t]` interlevel subcomplex of the prism `K̄`. -/
def atTimeChainIsoPrismSlice (t : ℤ) :
    ((K.atTime t).chainSubcomplex R).toChainComplex ≅ (prismInterlevel K R t t).toChainComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ (atTimePrismSliceEquiv K R t p).toModuleIso)
    (fun p q hpq ↦ by
      simp only [ComplexShape.down_Rel] at hpq; subst hpq
      refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
      change ((prismChainComplex K R).d (q + 1) q).hom (vertLift K R t (q + 1) x.1) =
        vertLift K R t q (((SemiSimplicialSet.chainComplex K.complex R).d (q + 1) q).hom x.1)
      rw [prismChainComplex_d K R q, SemiSimplicialSet.chainComplex_d]
      exact prismBoundary_vertLift K R t q x.2)
/-- Induced homology isomorphism `H_p(K_t; R) ≅ H_p(K̄[t, t])`. -/
def atTimeHomologyIsoPrismHomologyCC (t : ℤ) (p : ℕ) :
    ChainSubcomplex.relHomology ((K.atTime t).chainSubcomplex R) ⊥ bot_le p ≅
      prismHomologyCC K R t t p :=
  HomologicalComplex.homologyMapIso
    ((ChainSubcomplex.toChainComplexIsoRelChainComplexBot ((K.atTime t).chainSubcomplex R)).symm ≪≫
      atTimeChainIsoPrismSlice K R t ≪≫
      ChainSubcomplex.toChainComplexIsoRelChainComplexBot (prismInterlevel K R t t)) p
private def retractEndpointCell (t₀ : ℤ) : {p : ℕ} → PrismCell K p → PrismChain K R p
  | _, .vert σ _ _ _ => vertSingle K R σ t₀
  | _, .horiz _ _ _ _ => 0
private def retractEndpointMap (t₀ : ℤ) (p : ℕ) : PrismChain K R p →ₗ[R] PrismChain K R p :=
  Finsupp.linearCombination R (retractEndpointCell K R t₀)
private theorem retractEndpointMap_mem_slice (t₀ : ℤ) (p : ℕ) (x : PrismChain K R p) :
    retractEndpointMap K R t₀ p x ∈ (prismInterlevel K R t₀ t₀).level p := by
  rw [prismInterlevel_level, retractEndpointMap, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
  cases c with
  | vert σ _ _ _ =>
      simp only [retractEndpointCell, vertSingle_def]; split_ifs
      · exact Finsupp.single_mem_supported R 1 ⟨le_rfl, le_rfl⟩
      · exact zero_mem _
  | horiz _ _ _ _ => simp [retractEndpointCell]
private theorem retractEndpointMap_id_on_slice (t₀ : ℤ) (p : ℕ) {x : PrismChain K R p}
    (hx : x ∈ (prismInterlevel K R t₀ t₀).level p) : retractEndpointMap K R t₀ p x = x := by
  rw [prismInterlevel_level] at hx
  refine linear_eq_on_supported (f := retractEndpointMap K R t₀ p) (g := LinearMap.id)
    (fun c hc ↦ ?_) hx
  obtain ⟨hmin, hmax⟩ := hc
  cases c with
  | vert σ t hσmin hσmax =>
      simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
      have ht : t = t₀ := le_antisymm hmax hmin; subst t
      simp [retractEndpointMap, retractEndpointCell, vertSingle_of_aliveAt K R σ t₀ hσmin hσmax]
  | horiz _ _ _ _ =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax; omega
private theorem prismBoundary_retractEndpointMap (k₀ t₀ : ℤ) (ht₀ : t₀ = k₀ ∨ t₀ = k₀ + 1)
    (halive : ∀ {q : ℕ} (σ : K.Simplex q) (t : ℤ),
      k₀ ≤ t → t ≤ k₀ + 1 → t ≠ t₀ → K.minTime σ ≤ t → t ≤ K.maxTime σ →
        K.minTime σ ≤ k₀ ∧ k₀ + 1 ≤ K.maxTime σ)
    (p : ℕ) {x : PrismChain K R (p + 1)}
    (hx : x ∈ (prismInterlevel K R k₀ (k₀ + 1)).level (p + 1)) :
    prismBoundary K R p (retractEndpointMap K R t₀ (p + 1) x) =
      retractEndpointMap K R t₀ p (prismBoundary K R p x) := by
  rw [prismInterlevel_level] at hx
  refine linear_eq_on_supported
    (f := (prismBoundary K R p).comp (retractEndpointMap K R t₀ (p + 1)))
    (g := (retractEndpointMap K R t₀ p).comp (prismBoundary K R p)) (fun c hc ↦ ?_) hx
  obtain ⟨hmin, hmax⟩ := hc
  simp only [LinearMap.comp_apply, retractEndpointMap, Finsupp.linearCombination_single, one_smul,
    prismBoundary_single_one]
  cases c with
  | vert σ t hσmin hσmax =>
      simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
      have ht0_alive : K.minTime σ ≤ t₀ ∧ t₀ ≤ K.maxTime σ := by
        by_cases htt : t = t₀
        · subst htt; exact ⟨hσmin, hσmax⟩
        · have h := halive σ t hmin hmax htt hσmin hσmax
          rcases ht₀ with rfl | rfl <;> exact ⟨by omega, by omega⟩
      rw [retractEndpointCell, vertSingle_of_aliveAt K R σ t₀ ht0_alive.1 ht0_alive.2,
        prismBoundary_single_one, prismBoundaryCell_vert, prismBoundaryCell_vert, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, Finsupp.linearCombination_single, one_smul, retractEndpointCell,
          vertSingle_of_aliveAt K R (SemiSimplicialSet.face K.complex r σ) t₀
            ((K.face_minTime_le r σ).trans ht0_alive.1) (ht0_alive.2.trans (K.face_maxTime_ge r σ))]
  | horiz σ k hσmin hσmax =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax
      have hk : k = k₀ := by omega
      subst k; simp only [retractEndpointCell, map_zero]
      cases p with
      | zero =>
          rw [prismBoundaryCell_horiz_zero, map_sub, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single]; simp [retractEndpointCell]
      | succ q =>
          rw [prismBoundaryCell_horiz_succ, map_sub, map_sub, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, map_sum, Finset.sum_eq_zero fun r _ ↦ by
              rw [map_smul, Finsupp.linearCombination_single]; simp [retractEndpointCell]]
          simp [retractEndpointCell]
private def retractEndpointHomotopyCell (k₀ t₀ : ℤ) (ε : R) :
    {p : ℕ} → PrismCell K p → PrismChain K R (p + 1)
  | _, .vert σ t _ _ => if t = t₀ then 0 else ε • horizStepSingle K R σ k₀
  | _, .horiz _ _ _ _ => 0
private def retractEndpointHomotopyMap (k₀ t₀ : ℤ) (ε : R) (p : ℕ) :
    PrismChain K R p →ₗ[R] PrismChain K R (p + 1) :=
  Finsupp.linearCombination R (retractEndpointHomotopyCell K R k₀ t₀ ε)
private theorem retractEndpointHomotopyMap_mem (k₀ t₀ : ℤ) (ε : R) (p : ℕ) (x : PrismChain K R p) :
    retractEndpointHomotopyMap K R k₀ t₀ ε p x ∈
      (prismInterlevel K R k₀ (k₀ + 1)).level (p + 1) := by
  rw [prismInterlevel_level, retractEndpointHomotopyMap, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
  cases c with
  | vert σ _ _ _ =>
      simp only [retractEndpointHomotopyCell]; split_ifs
      · exact zero_mem _
      · refine Submodule.smul_mem _ ε ?_
        rw [horizStepSingle_def]; split_ifs
        · exact Finsupp.single_mem_supported R 1 ⟨le_rfl, le_rfl⟩
        · exact zero_mem _
  | horiz _ _ _ _ => simp [retractEndpointHomotopyCell]
private theorem retractEndpoint_homotopy_zero (k₀ t₀ : ℤ) (ε : R)
    (hε : (t₀ = k₀ + 1 ∧ ε = 1) ∨ (t₀ = k₀ ∧ ε = -1))
    (halive : ∀ {q : ℕ} (σ : K.Simplex q) (t : ℤ),
      k₀ ≤ t → t ≤ k₀ + 1 → t ≠ t₀ → K.minTime σ ≤ t → t ≤ K.maxTime σ →
        K.minTime σ ≤ k₀ ∧ k₀ + 1 ≤ K.maxTime σ)
    {x : PrismChain K R 0} (hx : x ∈ (prismInterlevel K R k₀ (k₀ + 1)).level 0) :
    prismBoundary K R 0 (retractEndpointHomotopyMap K R k₀ t₀ ε 0 x) =
      retractEndpointMap K R t₀ 0 x - x := by
  rw [prismInterlevel_level] at hx
  refine linear_eq_on_supported
    (f := (prismBoundary K R 0).comp (retractEndpointHomotopyMap K R k₀ t₀ ε 0))
    (g := retractEndpointMap K R t₀ 0 - LinearMap.id) (fun c hc ↦ ?_) hx
  obtain ⟨hmin, hmax⟩ := hc
  rcases c with ⟨σ, t, hσmin, hσmax⟩
  simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    retractEndpointHomotopyMap, retractEndpointMap, Finsupp.linearCombination_single, one_smul]
  by_cases htt : t = t₀
  · subst htt; simp [retractEndpointHomotopyCell, retractEndpointCell,
      vertSingle_of_aliveAt K R σ t hσmin hσmax]
  · have h := halive σ t hmin hmax htt hσmin hσmax
    rw [retractEndpointHomotopyCell, ite_eq_right_iff.mpr (fun heq ↦ absurd heq htt),
      map_smul, prismBoundary_horizStepSingle_zero K R σ k₀ h.1 h.2, retractEndpointCell]
    rcases hε with ⟨ht0, rfl⟩ | ⟨ht0, rfl⟩
    · have ht : t = k₀ := by omega
      subst t₀; subst t; rw [vertSingle_of_aliveAt K R σ k₀ hσmin hσmax]; simp
    · have ht : t = k₀ + 1 := by omega
      subst t₀; subst t; rw [vertSingle_of_aliveAt K R σ (k₀ + 1) hσmin hσmax]; simp [neg_sub]
private theorem retractEndpointHomotopyMap_vert_diff (k₀ t₀ : ℤ) (ε : R)
    (hε : (t₀ = k₀ + 1 ∧ ε = 1) ∨ (t₀ = k₀ ∧ ε = -1)) {q : ℕ} (σ : K.Simplex q)
    (hmin : K.minTime σ ≤ k₀) (hmax : k₀ + 1 ≤ K.maxTime σ) :
    retractEndpointHomotopyMap K R k₀ t₀ ε q
      (Finsupp.single (PrismCell.vert σ (k₀ + 1) (by omega) hmax) 1 -
        Finsupp.single (PrismCell.vert σ k₀ hmin (by omega)) 1) = - horizStepSingle K R σ k₀ := by
  rw [map_sub, retractEndpointHomotopyMap, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, retractEndpointHomotopyCell,
    retractEndpointHomotopyCell]
  have h1 : k₀ + 1 ≠ k₀ := by omega
  have h2 : k₀ ≠ k₀ + 1 := by omega
  rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, h2]
private theorem retractEndpoint_homotopy_succ (k₀ t₀ : ℤ) (ε : R)
    (hε : (t₀ = k₀ + 1 ∧ ε = 1) ∨ (t₀ = k₀ ∧ ε = -1))
    (halive : ∀ {q : ℕ} (σ : K.Simplex q) (t : ℤ),
      k₀ ≤ t → t ≤ k₀ + 1 → t ≠ t₀ → K.minTime σ ≤ t → t ≤ K.maxTime σ →
        K.minTime σ ≤ k₀ ∧ k₀ + 1 ≤ K.maxTime σ)
    (q : ℕ) {x : PrismChain K R (q + 1)}
    (hx : x ∈ (prismInterlevel K R k₀ (k₀ + 1)).level (q + 1)) :
    prismBoundary K R (q + 1) (retractEndpointHomotopyMap K R k₀ t₀ ε (q + 1) x) +
      retractEndpointHomotopyMap K R k₀ t₀ ε q (prismBoundary K R q x) =
        retractEndpointMap K R t₀ (q + 1) x - x := by
  rw [prismInterlevel_level] at hx
  refine linear_eq_on_supported
    (f := (prismBoundary K R (q + 1)).comp (retractEndpointHomotopyMap K R k₀ t₀ ε (q + 1)) +
      (retractEndpointHomotopyMap K R k₀ t₀ ε q).comp (prismBoundary K R q))
    (g := retractEndpointMap K R t₀ (q + 1) - LinearMap.id) (fun c hc ↦ ?_) hx
  obtain ⟨hmin, hmax⟩ := hc
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    prismBoundary_single_one, retractEndpointMap, retractEndpointHomotopyMap,
    Finsupp.linearCombination_single, one_smul]
  cases c with
  | vert σ t hσmin hσmax =>
      simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
      by_cases htt : t = t₀
      · subst htt; simp only [retractEndpointHomotopyCell, ↓reduceIte, map_zero, zero_add,
          retractEndpointCell, vertSingle_of_aliveAt K R σ t hσmin hσmax,
          prismBoundaryCell_vert, map_sum, sub_self]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [map_smul, Finsupp.linearCombination_single]; simp [retractEndpointHomotopyCell]
      · have h := halive σ t hmin hmax htt hσmin hσmax
        rw [retractEndpointHomotopyCell, ite_eq_right_iff.mpr (fun heq ↦ absurd heq htt),
          map_smul, prismBoundary_horizStepSingle_succ K R q σ k₀ h.1 h.2,
          retractEndpointCell, prismBoundaryCell_vert, map_sum]
        have htail : (∑ r : Fin (q + 2), Finsupp.linearCombination R
            (retractEndpointHomotopyCell K R k₀ t₀ ε)
            ((-1 : R) ^ (r : ℕ) • Finsupp.single
              (PrismCell.vert (SemiSimplicialSet.face K.complex r σ) t
                ((K.face_minTime_le r σ).trans hσmin) (hσmax.trans (K.face_maxTime_ge r σ))) 1)) =
            ε • horizSegLift K R k₀ (k₀ + 1) q
              (SemiSimplicialSet.boundary K.complex R q (Finsupp.single σ 1)) := by
          rw [SemiSimplicialSet.boundary_single_one, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, map_smul, Finsupp.linearCombination_single, horizSegLift_single,
            horizSegSingle_succ, retractEndpointHomotopyCell,
            ite_eq_right_iff.mpr (fun heq ↦ absurd heq htt), one_smul, one_smul]
          rcases hε with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        rw [htail]
        rcases hε with ⟨ht0, rfl⟩ | ⟨ht0, rfl⟩
        · have ht : t = k₀ := by omega
          subst t₀; subst t
          rw [vertSingle_of_aliveAt K R σ k₀ hσmin hσmax]; simp only [one_smul]; abel
        · have ht : t = k₀ + 1 := by omega
          subst t₀; subst t
          rw [vertSingle_of_aliveAt K R σ (k₀ + 1) hσmin hσmax]
          simp only [neg_one_smul, neg_sub]; abel
  | horiz σ k hσmin hσmax =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax
      have hk : k = k₀ := by omega
      subst k; simp only [retractEndpointHomotopyCell, map_zero, zero_add, retractEndpointCell,
        zero_sub]
      cases q with
      | zero =>
          rw [prismBoundaryCell_horiz_zero]
          simpa [retractEndpointHomotopyMap, horizStepSingle_of_mem K R σ k₀ hσmin hσmax] using
            retractEndpointHomotopyMap_vert_diff K R k₀ t₀ ε hε σ hσmin hσmax
      | succ m =>
          rw [prismBoundaryCell_horiz_succ, map_sub, map_sum, Finset.sum_eq_zero fun r _ ↦ by
            rw [map_smul, Finsupp.linearCombination_single]; simp [retractEndpointHomotopyCell],
            sub_zero]
          simpa [retractEndpointHomotopyMap, horizStepSingle_of_mem K R σ k₀ hσmin hσmax] using
            retractEndpointHomotopyMap_vert_diff K R k₀ t₀ ε hε σ hσmin hσmax
private def prismSliceRetractHomotopyEquiv (k₀ b t₀ : ℤ) (hb : b = k₀ + 1) (ε : R)
    (ht₀_le : k₀ ≤ t₀) (ht₀_ge : t₀ ≤ k₀ + 1) (hε : (t₀ = k₀ + 1 ∧ ε = 1) ∨ (t₀ = k₀ ∧ ε = -1))
    (halive : ∀ {q : ℕ} (σ : K.Simplex q) (t : ℤ),
      k₀ ≤ t → t ≤ k₀ + 1 → t ≠ t₀ → K.minTime σ ≤ t → t ≤ K.maxTime σ →
        K.minTime σ ≤ k₀ ∧ k₀ + 1 ≤ K.maxTime σ) :
    HomotopyEquiv (prismInterlevel K R t₀ t₀).toChainComplex
      (prismInterlevel K R k₀ b).toChainComplex := by
  subst hb
  exact
    { hom := { f := fun p ↦ ModuleCat.ofHom <|
                 Submodule.inclusion (prismInterlevel_mono K R ht₀_le ht₀_ge p)
               comm' := fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }
      inv := { f := fun p ↦ ModuleCat.ofHom <| ((retractEndpointMap K R t₀ p).comp
                 ((prismInterlevel K R k₀ (k₀ + 1)).level p).subtype).codRestrict _
                 fun x ↦ retractEndpointMap_mem_slice K R t₀ p x.1
               comm' := fun p q hpq ↦ by
                 simp only [ComplexShape.down_Rel] at hpq; subst hpq
                 refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
                 change ((prismChainComplex K R).d (q + 1) q).hom
                     (retractEndpointMap K R t₀ (q + 1) x.1) =
                   retractEndpointMap K R t₀ q (((prismChainComplex K R).d (q + 1) q).hom x.1)
                 rw [prismChainComplex_d K R q]
                 exact prismBoundary_retractEndpointMap K R k₀ t₀ (by omega) (@halive) q x.2 }
      homotopyHomInvId := Homotopy.ofEq <| HomologicalComplex.hom_ext _ _ fun p ↦
        ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
          retractEndpointMap_id_on_slice K R t₀ p x.2
      homotopyInvHomId := chainHomotopyOfMaps
        (fun p ↦ ModuleCat.ofHom <| ((retractEndpointHomotopyMap K R k₀ t₀ ε p).comp
          ((prismInterlevel K R k₀ (k₀ + 1)).level p).subtype).codRestrict _
          fun x ↦ retractEndpointHomotopyMap_mem K R k₀ t₀ ε p x.1) _ _
        (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
          change ((prismChainComplex K R).d 1 0).hom
              (retractEndpointHomotopyMap K R k₀ t₀ ε 0 x.1) =
            retractEndpointMap K R t₀ 0 x.1 - x.1
          rw [prismChainComplex_d K R 0]
          exact retractEndpoint_homotopy_zero K R k₀ t₀ ε hε (@halive) x.2)
        (fun q ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
          change ((prismChainComplex K R).d (q + 2) (q + 1)).hom
              (retractEndpointHomotopyMap K R k₀ t₀ ε (q + 1) x.1) +
            retractEndpointHomotopyMap K R k₀ t₀ ε q
              (((prismChainComplex K R).d (q + 1) q).hom x.1) =
            retractEndpointMap K R t₀ (q + 1) x.1 - x.1
          rw [prismChainComplex_d K R (q + 1), prismChainComplex_d K R q]
          exact retractEndpoint_homotopy_succ K R k₀ t₀ ε hε (@halive) q x.2) }
/-- Deformation-retraction chain homotopy equivalence between `C_•(K̄[2i+1, 2i+1]; R)` and
`C_•(K̄[2i, 2i+1]; R)` induced by `K_{2i} ⊆ K_{2i+1}` (`Section 3`). -/
def prismSliceHomotopyEquivLeft (i : ℤ) (hi0 : 0 ≤ 2 * i) (hi1 : 2 * i + 1 ≤ K.length) :
    HomotopyEquiv (prismInterlevel K R (2 * i + 1) (2 * i + 1)).toChainComplex
      (prismInterlevel K R (2 * i) (2 * i + 1)).toChainComplex :=
  prismSliceRetractHomotopyEquiv K R (2 * i) (2 * i + 1) (2 * i + 1) rfl 1 (by omega) le_rfl
    (Or.inl ⟨rfl, rfl⟩) fun σ t _ _ _ hmin hmax ↦ by
      have ht : t = 2 * i := by omega
      subst ht; exact ⟨hmin, K.even_le_succ σ i hi0 hi1 hmin hmax⟩
/-- Deformation-retraction chain homotopy equivalence between `C_•(K̄[2i-1, 2i-1]; R)` and
`C_•(K̄[2i-1, 2i]; R)` induced by `K_{2i} ⊆ K_{2i-1}` (`Section 3`). -/
def prismSliceHomotopyEquivRight (i : ℤ) (hi0 : 1 ≤ 2 * i) (hi1 : 2 * i ≤ K.length) :
    HomotopyEquiv (prismInterlevel K R (2 * i - 1) (2 * i - 1)).toChainComplex
      (prismInterlevel K R (2 * i - 1) (2 * i)).toChainComplex :=
  prismSliceRetractHomotopyEquiv K R (2 * i - 1) (2 * i) (2 * i - 1) (by omega) (-1) le_rfl
    (by omega) (Or.inr ⟨rfl, rfl⟩) fun σ t _ _ _ hmin hmax ↦ by
      have ht : t = 2 * i := by omega
      subst ht; exact ⟨K.even_le_pred σ i hi0 hi1 hmin hmax, by omega⟩
/-- Induced homology isomorphism `H_p(K̄[2i+1, 2i+1]) ≅ H_p(K̄[2i, 2i+1])` (`Section 3`). -/
def prismHomologyCCIsoLeft (i : ℤ) (hi0 : 0 ≤ 2 * i) (hi1 : 2 * i + 1 ≤ K.length) (p : ℕ) :
    prismHomologyCC K R (2 * i + 1) (2 * i + 1) p ≅ prismHomologyCC K R (2 * i) (2 * i + 1) p :=
  (HomologicalComplex.homologyMapIso (ChainSubcomplex.toChainComplexIsoRelChainComplexBot
      (prismInterlevel K R (2 * i + 1) (2 * i + 1))).symm p) ≪≫
    ((prismSliceHomotopyEquivLeft K R i hi0 hi1).toHomologyIso p) ≪≫
    (HomologicalComplex.homologyMapIso (ChainSubcomplex.toChainComplexIsoRelChainComplexBot
      (prismInterlevel K R (2 * i) (2 * i + 1))) p)
/-- Induced homology isomorphism `H_p(K̄[2i-1, 2i-1]) ≅ H_p(K̄[2i-1, 2i])` (`Section 3`). -/
def prismHomologyCCIsoRight (i : ℤ) (hi0 : 1 ≤ 2 * i) (hi1 : 2 * i ≤ K.length) (p : ℕ) :
    prismHomologyCC K R (2 * i - 1) (2 * i - 1) p ≅ prismHomologyCC K R (2 * i - 1) (2 * i) p :=
  (HomologicalComplex.homologyMapIso (ChainSubcomplex.toChainComplexIsoRelChainComplexBot
      (prismInterlevel K R (2 * i - 1) (2 * i - 1))).symm p) ≪≫
    ((prismSliceHomotopyEquivRight K R i hi0 hi1).toHomologyIso p) ≪≫
    (HomologicalComplex.homologyMapIso (ChainSubcomplex.toChainComplexIsoRelChainComplexBot
      (prismInterlevel K R (2 * i - 1) (2 * i))) p)

end PrismLifts
end Papers.arxiv_2502_17704
end
