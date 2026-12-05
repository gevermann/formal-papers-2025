module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Near-Feasible Solutions to
   Complex Stable Matching Problems", arXiv:2502.02503, https://arxiv.org/abs/2502.02503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2502_02503.Polyhedra
public import Papers.arxiv_2502_02503.Scarf

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Near-Feasible Stable Hypergraph Matchings and Stable Fixtures

Formalization of Section 2.1 (`main.tex:146-165, 211-228`) and Section 3 (`main.tex:305-470`)
of Gergely Csáji, *Near-Feasible Solutions to Complex Stable Matching Problems*
(`arXiv:2502.02503`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `SHMInstance`: an instance of Stable Hypergraph Matching (`SHM`) with capacities and weak
  preference orders (possibly with ties).
- `SHMInstance.IsFractionalMatching`, `SHMInstance.IsIntegralMatching`,
  `SHMInstance.IsBlockedBy`, `SHMInstance.IsStable`: fractional/integral matchings, blocking
  edges (Definition 1), and stability (Definition 2).
- `IndexedSHM`: indexed-hyperedge generalization used for adding parallel singleton dummy edges
  in Claim 1 (`claim:hyp-saturated`).
- `SHMAlgStep`: one iteration of Algorithm 1 (`alg:shm`).

## Main results

- `SHMInstance.isStable_of_tieBreak`: tie-breaking preserves stability (`main.tex:312-316`).
- `IndexedSHM.exists_fractional_stable_extremePoint`: Scarf reduction (`main.tex:320-332`).
- `SHMInstance.addDummyEdges_all_saturated` and `SHMInstance.isStable_restrict_of_addDummyEdges`:
  **Claim 1** (`claim:hyp-saturated`, `main.tex:336-350`).
- `IndexedSHM.rounding_stable` and `SHMInstance.rounding_stable`:
  **Lemma 1** (`lemma:hyp-1`, `main.tex:356-370`).
- `shm_near_feasible_stable_matching`: **Theorem 1** (`main.tex:408-458`), with explicit
  Algorithm 1 execution bound `≤ Fintype.card V + 1` iterations (proving the sharp bound for
  every `1 ≤ ℓ`, generalizing `2 ≤ ℓ`).
- `stableFixtures_near_feasible_stable_matching`: **Theorem 2** (`main.tex:464-466`) for Stable
  Fixtures (graphs, `ℓ = 2`).
- `shm_nonvacuity_triangle`: concrete non-degenerate intended-domain witness on `K₃` with cyclic
  preferences (where no exact integral stable matching exists under `q ≡ 1`).
-/

public section

namespace Papers.arxiv_2502_02503

open Finset Matrix Set

/-! ## Indexed Hypergraph Matching Model -/

/-- An indexed hypergraph matching instance on vertex type `V` and hyperedge index type `E`,
allowing parallel hyperedges (for Claim 1's dummy singleton edges `e_v^1, ..., e_v^{q(v)}`). -/
@[ext]
structure IndexedSHM (V E : Type*) where
  /-- The nonempty vertex set of each hyperedge. -/
  verts : E → Finset V
  /-- Every hyperedge contains at least one vertex (`main.tex:147`). -/
  nonempty_verts : ∀ e, (verts e).Nonempty
  /-- Integer capacity `q(v) ∈ ℤ₊` of each vertex `v` (`main.tex:214`). -/
  cap : V → ℕ
  /-- Weak preference order `≽_v` of vertex `v` over edges (`main.tex:214`). -/
  pref : V → WeakPref E

namespace IndexedSHM

variable {V E : Type*}

/-- Replace the capacity vector `q` of `I` with `q'`. -/
def withCap (I : IndexedSHM V E) (q' : V → ℕ) : IndexedSHM V E where
  verts := I.verts
  nonempty_verts := I.nonempty_verts
  cap := q'
  pref := I.pref

/-- Replace the preference profile of `I` with `pref'`. -/
def withPref (I : IndexedSHM V E) (pref' : V → WeakPref E) : IndexedSHM V E where
  verts := I.verts
  nonempty_verts := I.nonempty_verts
  cap := I.cap
  pref := pref'

/-- The incidence matrix `A` of the hypergraph: `A v e = 1` if `v ∈ verts e`, else `0`. -/
noncomputable def incidenceMatrix (I : IndexedSHM V E) : Matrix V E ℝ := by
  classical
  exact Matrix.of fun v e => if v ∈ I.verts e then 1 else 0

/-- Total load `|M(v)| = ∑_{e ∋ v} M(e)` at vertex `v` (`main.tex:162`). -/
noncomputable def vertexLoad [Fintype E] (I : IndexedSHM V E) (M : E → ℝ) (v : V) : ℝ :=
  (I.incidenceMatrix *ᵥ M) v

theorem vertexLoad_eq_sum [Fintype E] [DecidableEq V] (I : IndexedSHM V E) (M : E → ℝ) (v : V) :
    I.vertexLoad M v = ∑ e : E, if v ∈ I.verts e then M e else 0 := by
  classical
  simp only [vertexLoad, incidenceMatrix, mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem sum_vertexLoad_eq_sum_card [Fintype V] [Fintype E] (I : IndexedSHM V E) (M : E → ℝ) :
    ∑ v : V, I.vertexLoad M v = ∑ e : E, M e * (I.verts e).card := by
  classical
  simp_rw [vertexLoad_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (Finset.univ.filter fun v : V => v ∈ I.verts e).card = (I.verts e).card := by
    congr 1; ext v; simp
  rw [hcard]

/-- A fractional matching satisfies `M : E → [0, 1]` and `|M(v)| ≤ q(v)` (`main.tex:152-155`). -/
def IsFractionalMatching [Fintype E] (I : IndexedSHM V E) (M : E → ℝ) : Prop :=
  (∀ e, 0 ≤ M e ∧ M e ≤ 1) ∧ ∀ v, I.vertexLoad M v ≤ I.cap v

/-- An integral matching is a fractional matching with values in `{0, 1}` (`main.tex:156`). -/
def IsIntegralMatching [Fintype E] (I : IndexedSHM V E) (M : E → ℝ) : Prop :=
  I.IsFractionalMatching M ∧ ∀ e, M e = 0 ∨ M e = 1

/-- **Definition 1 (`main.tex:216-218`)**: An edge `f` blocks a (fractional) matching `M` if
`M f < 1` and for every `v ∈ f`, either `v` is unsaturated or there is `e ∋ v` with `M e > 0`
and `f ≻_v e`. -/
def IsBlockedBy [Fintype E] (I : IndexedSHM V E) (M : E → ℝ) (f : E) : Prop :=
  M f < 1 ∧ ∀ v ∈ I.verts f,
    I.vertexLoad M v < I.cap v ∨ ∃ e : E, v ∈ I.verts e ∧ 0 < M e ∧ (I.pref v).gt f e

/-- **Definition 2 (`main.tex:223-225`)**: `M` is stable if no edge blocks it. -/
def IsStable [Fintype E] (I : IndexedSHM V E) (M : E → ℝ) : Prop :=
  ∀ f : E, ¬ I.IsBlockedBy M f

/-- Stability under a strict tie-broken preference profile implies stability under the original
weak preferences (`main.tex:312-316`). -/
theorem isStable_of_refinement [Fintype E] (I : IndexedSHM V E) (pref' : V → WeakPref E)
    (href : ∀ v e₁ e₂, (I.pref v).gt e₁ e₂ → (pref' v).gt e₁ e₂) {M : E → ℝ}
    (hstab : (I.withPref pref').IsStable M) : I.IsStable M := by
  intro f ⟨hflt, hblock⟩
  refine hstab f ⟨hflt, fun v hv => ?_⟩
  rcases hblock v hv with hunsat | ⟨e, hve, hMe, hgt⟩
  · exact Or.inl hunsat
  · exact Or.inr ⟨e, hve, hMe, href v f e hgt⟩

/-! ### Scarf Matrix Formulation and Lemma 1 (`lemma:hyp-1`) -/

/-- The stacked Scarf matrix `Q = [A; I]` of `I` (`main.tex:322`). -/
noncomputable def scarfMatrix (I : IndexedSHM V E) : Matrix (V ⊕ E) E ℝ := by
  classical
  exact Matrix.of fun r e =>
    match r with
    | Sum.inl v => I.incidenceMatrix v e
    | Sum.inr f => if f = e then 1 else 0

/-- The Scarf RHS vector `d` equal to `q(v)` on vertex rows and `1` on edge rows
(`main.tex:324`). -/
def scarfRHS (I : IndexedSHM V E) : V ⊕ E → ℝ
  | Sum.inl v => (I.cap v : ℝ)
  | Sum.inr _ => 1

/-- Row preferences for Scarf's Lemma (`main.tex:326-327`). -/
def scarfPref (I : IndexedSHM V E) : V ⊕ E → WeakPref E
  | Sum.inl v => I.pref v
  | Sum.inr _ =>
      { ge := fun _ _ => True
        refl := fun _ => trivial
        trans := fun _ _ => trivial
        total := fun _ _ => Or.inl trivial }

theorem scarfMatrix_mulVec_inl [Fintype E] (I : IndexedSHM V E) (x : E → ℝ) (v : V) :
    (I.scarfMatrix *ᵥ x) (Sum.inl v) = I.vertexLoad x v := by
  simp only [scarfMatrix, vertexLoad, mulVec, dotProduct, Matrix.of_apply]

theorem scarfMatrix_mulVec_inr [Fintype E] (I : IndexedSHM V E) (x : E → ℝ) (f : E) :
    (I.scarfMatrix *ᵥ x) (Sum.inr f) = x f := by
  classical
  simp only [scarfMatrix, mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single f]
  · simp
  · intro e _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ f) h

theorem mem_nonnegPolyhedron_scarf_iff [Fintype E] (I : IndexedSHM V E) (x : E → ℝ) :
    x ∈ nonnegPolyhedron I.scarfMatrix I.scarfRHS ↔ I.IsFractionalMatching x := by
  rw [mem_nonnegPolyhedron_iff]
  constructor
  · rintro ⟨hQx, hx0⟩
    refine ⟨fun e => ⟨hx0 e, ?_⟩, fun v => ?_⟩
    · simpa only [scarfMatrix_mulVec_inr, scarfRHS] using hQx (Sum.inr e)
    · simpa only [scarfMatrix_mulVec_inl, scarfRHS] using hQx (Sum.inl v)
  · rintro ⟨hx01, hcap⟩
    refine ⟨fun r => ?_, fun e => (hx01 e).1⟩
    cases r with
    | inl v => simpa only [scarfMatrix_mulVec_inl, scarfRHS] using hcap v
    | inr e => simpa only [scarfMatrix_mulVec_inr, scarfRHS] using (hx01 e).2

/-- **Scarf correspondence (`main.tex:329-332`)**: for strict preferences, a fractional matching
is stable iff it is Scarf-dominating for `(Q, d)`. -/
theorem isStable_iff_isScarfDominating [Fintype E] (I : IndexedSHM V E)
    {x : E → ℝ} (hM : I.IsFractionalMatching x) :
    I.IsStable x ↔ IsScarfDominating I.scarfMatrix I.scarfRHS I.scarfPref x := by
  classical
  rw [isScarfDominating_iff]
  constructor
  · intro hstab f
    by_cases hxf : x f = 1
    · refine ⟨Sum.inr f, by simp [scarfMatrix], by rw [scarfMatrix_mulVec_inr, scarfRHS, hxf],
        fun _ _ => trivial⟩
    · have hflt : x f < 1 := lt_of_le_of_ne (hM.1 f).2 hxf
      have hnot := hstab f
      simp only [IsBlockedBy, hflt, true_and, not_forall, not_or, not_lt, not_exists,
        not_and] at hnot
      obtain ⟨v, hvf, hsat, hpref⟩ := hnot
      refine ⟨Sum.inl v, by simp [scarfMatrix, incidenceMatrix, hvf], ?_, fun k hk => ?_⟩
      · rw [scarfMatrix_mulVec_inl, scarfRHS]
        exact le_antisymm (hM.2 v) hsat
      · have hvk : v ∈ I.verts k := by
          by_contra hnot
          simp [scarfMatrix, incidenceMatrix, hnot] at hk
        have hxk : 0 < x k := by
          simpa [scarfMatrix, incidenceMatrix, hvk] using hk
        by_contra hnot
        exact hpref k hvk hxk (((I.pref v).not_ge_iff_gt).1 hnot)
  · intro hdom f ⟨hflt, hblock⟩
    obtain ⟨r, hQpos, htight, hpref⟩ := hdom f
    cases r with
    | inr f' =>
      have heq : f' = f := by
        by_contra hne
        simp [scarfMatrix, hne] at hQpos
      subst heq
      rw [scarfMatrix_mulVec_inr, scarfRHS] at htight
      linarith
    | inl v =>
      have hvf : v ∈ I.verts f := by
        by_contra hnot
        simp [scarfMatrix, incidenceMatrix, hnot] at hQpos
      rw [scarfMatrix_mulVec_inl, scarfRHS] at htight
      rcases hblock v hvf with hunsat | ⟨e, hve, hxe, hgt⟩
      · linarith
      · have hpos : 0 < I.scarfMatrix (Sum.inl v) e * x e := by
          simpa [scarfMatrix, incidenceMatrix, hve] using hxe
        exact ((I.pref v).gt_iff f e).1 hgt |>.2 (hpref e hpos)

/-- Every `IndexedSHM` whose vertex preferences are strict on incident edges has a
Scarf-dominating extreme point `x*` (`main.tex:332`). -/
theorem exists_scarf_dominating_extremePoint [Finite V] [Fintype E] (I : IndexedSHM V E)
    (hstrict : ∀ v e₁ e₂, v ∈ I.verts e₁ → v ∈ I.verts e₂ →
      (I.pref v).ge e₁ e₂ → (I.pref v).ge e₂ e₁ → e₁ = e₂) :
    ∃ x ∈ (nonnegPolyhedron I.scarfMatrix I.scarfRHS).extremePoints ℝ,
      IsScarfDominating I.scarfMatrix I.scarfRHS I.scarfPref x := by
  classical
  have := Fintype.ofFinite V
  refine scarf_lemma I.scarfMatrix I.scarfRHS I.scarfPref ?_ ?_ ?_ ?_
  · intro r e
    cases r with
    | inl v => simp only [scarfMatrix, incidenceMatrix, Matrix.of_apply]; split_ifs <;> norm_num
    | inr f => simp only [scarfMatrix, Matrix.of_apply]; split_ifs <;> norm_num
  · intro e
    exact ⟨Sum.inr e, by simp [scarfMatrix]⟩
  · intro r
    cases r with
    | inl v => exact Nat.cast_nonneg _
    | inr _ => exact zero_le_one
  · intro r j k hj hk h1 h2
    cases r with
    | inl v =>
      have hvj : v ∈ I.verts j := by by_contra h; simp [scarfMatrix, incidenceMatrix, h] at hj
      have hvk : v ∈ I.verts k := by by_contra h; simp [scarfMatrix, incidenceMatrix, h] at hk
      exact hstrict v j k hvj hvk h1 h2
    | inr f =>
      have hfj : f = j := by by_contra hne; simp [scarfMatrix, hne] at hj
      have hfk : f = k := by by_contra hne; simp [scarfMatrix, hne] at hk
      exact hfj.symm.trans hfk

/-- Modified capacities `q'` from **Lemma 1** (`lemma:hyp-1`, `main.tex:360-361`) for an
integral vector `y : E → ℕ` (with `y e ∈ {0, 1}`). -/
noncomputable def roundedCap [Fintype E] (I : IndexedSHM V E) (x y : E → ℝ) (v : V) : ℕ := by
  classical
  exact if I.vertexLoad x v = I.cap v then
    (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ y e = 1).card
  else
    max (I.cap v) (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ y e = 1).card

theorem vertexLoad_eq_card_of_zero_one [Fintype E] (I : IndexedSHM V E) {y : E → ℝ}
    (hy01 : ∀ e, y e = 0 ∨ y e = 1) (v : V)
    [DecidablePred fun e : E => v ∈ I.verts e ∧ y e = 1] :
    I.vertexLoad y v = ((Finset.univ.filter fun e : E => v ∈ I.verts e ∧ y e = 1).card : ℝ) := by
  classical
  rw [vertexLoad_eq_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases hy01 e with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Lemma 1 (`lemma:hyp-1`, `main.tex:356-370`)**:
Let `x*` be a Scarf-dominating solution on `{Q x ≤ d, x ≥ 0}`, and let `y : E → ℝ` be a
`{0, 1}`-valued vector agreeing with `x*` wherever `x* e = 0` or `x* e = 1`. With `q'` defined
as `A_v y` if `A_v x* = q(v)` and `max (q v) (A_v y)` otherwise, `y` is a feasible and stable
integral matching with respect to `q'`. -/
theorem rounding_stable [Fintype E] (I : IndexedSHM V E) {x y : E → ℝ}
    (hx : x ∈ nonnegPolyhedron I.scarfMatrix I.scarfRHS)
    (hdom : IsScarfDominating I.scarfMatrix I.scarfRHS I.scarfPref x)
    (hy01 : ∀ e, y e = 0 ∨ y e = 1)
    (hy0 : ∀ e, x e = 0 → y e = 0) (hy1 : ∀ e, x e = 1 → y e = 1) :
    let q' := I.roundedCap x y
    (I.withCap q').IsIntegralMatching y ∧ (I.withCap q').IsStable y := by
  classical
  intro q'
  have hload_card (v : V) : I.vertexLoad y v =
      ((Finset.univ.filter fun e : E => v ∈ I.verts e ∧ y e = 1).card : ℝ) :=
    I.vertexLoad_eq_card_of_zero_one hy01 v
  have hfeas : (I.withCap q').IsIntegralMatching y := by
    refine ⟨⟨fun e => ?_, fun v => ?_⟩, hy01⟩
    · rcases hy01 e with h0 | h1
      · simp [h0]
      · simp [h1]
    · change I.vertexLoad y v ≤ (q' v : ℝ)
      rw [hload_card v]
      dsimp only [q', roundedCap]
      split_ifs
      · exact le_rfl
      · exact_mod_cast le_max_right (I.cap v) _
  refine ⟨hfeas, fun f ⟨hflt, hblock⟩ => ?_⟩
  obtain ⟨r, hQpos, htight, hpref⟩ := (isScarfDominating_iff _ _ _ _).1 hdom f
  cases r with
  | inr f' =>
    have heq : f' = f := by by_contra hne; simp [scarfMatrix, hne] at hQpos
    subst heq
    rw [scarfMatrix_mulVec_inr, scarfRHS] at htight
    have := hy1 f' htight
    linarith
  | inl v =>
    have hvf : v ∈ I.verts f := by
      by_contra hnot; simp [scarfMatrix, incidenceMatrix, hnot] at hQpos
    rw [scarfMatrix_mulVec_inl, scarfRHS] at htight
    have hq'v : (q' v : ℝ) = I.vertexLoad y v := by
      dsimp only [q', roundedCap]
      rw [ite_eq_left_iff.2 (fun h => absurd htight h), hload_card v]
    rcases hblock v hvf with hunsat | ⟨e, hve, hye, hgt⟩
    · change I.vertexLoad y v < (q' v : ℝ) at hunsat
      linarith
    · have hxe_pos : 0 < x e := by
        have hxe0 : 0 ≤ x e := (mem_nonnegPolyhedron_iff.1 hx).2 e
        refine lt_of_le_of_ne hxe0 fun h0 => ?_
        linarith [hy0 e h0.symm]
      have hpos : 0 < I.scarfMatrix (Sum.inl v) e * x e := by
        have hve' : v ∈ I.verts e := hve
        simp only [scarfMatrix, incidenceMatrix, Matrix.of_apply, hve', ↓reduceIte, one_mul]
        exact hxe_pos
      exact ((I.pref v).gt_iff f e).1 hgt |>.2 (hpref e hpos)

/-! ### Algorithm 1 (`alg:shm`, `main.tex:381-405`) and Proof of Theorem 1 -/

/-- State of Algorithm 1 (`alg:shm`) during iterative rounding: remaining vertex rows `R`,
flag `agg` indicating whether the aggregate capacity row is still active, and current vector
`z : E → ℝ`. -/
structure SHMAlgState (V E : Type*) where
  /-- Remaining vertex equality rows. -/
  remRows : Finset V
  /-- Whether the aggregate capacity row `∑ e, x e * |e| = ∑ v, q v` is still present. -/
  hasAgg : Bool
  /-- Current fractional solution `z`. -/
  vec : E → ℝ

/-- The polytope of Algorithm 1 at state `(R, agg)` with fixed integral variables from `z₀`
(`main.tex:398`). -/
def shmPolytope [Fintype V] [Fintype E] (I : IndexedSHM V E) (R : Finset V) (agg : Bool)
    (z₀ : E → ℝ) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
    (∀ v ∈ R, I.vertexLoad x v = I.cap v) ∧
    (agg = true → ∑ e : E, x e * (I.verts e).card = ∑ v : V, (I.cap v : ℝ)) ∧
    (∀ e, z₀ e = 0 → x e = 0) ∧ (∀ e, z₀ e = 1 → x e = 1)}

/-- One iteration of Algorithm 1 (`alg:shm`, `main.tex:391-401`): given a non-integral extreme
point `z`, delete a vertex row with `≤ ℓ` fractional incident edges, or (if none exists and at
most 1 fractional variable remains) delete the aggregate row, and move to an extreme point
maximizing `∑ e, x e * |e|`. -/
def SHMAlgStep [Fintype V] [Fintype E] (I : IndexedSHM V E) (ℓ : ℕ)
    (s₁ s₂ : SHMAlgState V E) : Prop := by
  classical
  exact (∃ e, 0 < s₁.vec e ∧ s₁.vec e < 1) ∧
    ((∃ v ∈ s₁.remRows,
        (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < s₁.vec e ∧ s₁.vec e < 1).card ≤ ℓ ∧
        s₂.remRows = s₁.remRows.erase v ∧ s₂.hasAgg = s₁.hasAgg) ∨
     ((∀ v ∈ s₁.remRows,
        ℓ < (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < s₁.vec e ∧ s₁.vec e < 1).card) ∧
      s₁.hasAgg = true ∧
      (Finset.univ.filter fun e : E => 0 < s₁.vec e ∧ s₁.vec e < 1).card ≤ 1 ∧
      s₂.remRows = s₁.remRows ∧ s₂.hasAgg = false)) ∧
    s₂.vec ∈ (I.shmPolytope s₂.remRows s₂.hasAgg s₁.vec).extremePoints ℝ ∧
    ∀ y ∈ I.shmPolytope s₂.remRows s₂.hasAgg s₁.vec,
      ∑ e : E, y e * (I.verts e).card ≤ ∑ e : E, s₂.vec e * (I.verts e).card

/-- Multi-step execution trace of Algorithm 1 (`alg:shm`) taking exactly `n` iterations. -/
def SHMAlgTrace [Fintype V] [Fintype E] (I : IndexedSHM V E) (ℓ : ℕ) :
    ℕ → SHMAlgState V E → SHMAlgState V E → Prop
  | 0, s₁, s₂ => s₁ = s₂
  | n + 1, s₁, s₃ => ∃ s₂, I.SHMAlgStep ℓ s₁ s₂ ∧ I.SHMAlgTrace ℓ n s₂ s₃

private theorem shmPolytope_eq_box [Fintype V] [Fintype E] [DecidableEq V]
    (I : IndexedSHM V E) (R : Finset V) (agg : Bool) (z₀ : E → ℝ)
    [DecidablePred fun e : E => z₀ e = 0 ∨ z₀ e = 1] :
    let A : Matrix (Option V) E ℝ := Matrix.of fun r e =>
      match r with
      | some v => I.incidenceMatrix v e
      | none => ((I.verts e).card : ℝ)
    let b : Option V → ℝ := fun r =>
      match r with
      | some v => (I.cap v : ℝ)
      | none => ∑ v : V, (I.cap v : ℝ)
    let Erows : Finset (Option V) :=
      (if agg then {none} else ∅) ∪ R.image some
    let fixed : Finset E := Finset.univ.filter fun e => z₀ e = 0 ∨ z₀ e = 1
    I.shmPolytope R agg z₀ =
      {x : E → ℝ | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
        (∀ i ∈ (∅ : Finset (Option V)), (A *ᵥ x) i ≤ b i) ∧
        (∀ i ∈ Erows, (A *ᵥ x) i = b i) ∧
        (∀ e ∈ fixed, x e = z₀ e)} := by
  classical
  intro A b Erows fixed
  ext x
  simp only [shmPolytope, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and, Erows, fixed, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ]
  have hmul_some (v : V) : (A *ᵥ x) (some v) = I.vertexLoad x v := rfl
  have hmul_none : (A *ᵥ x) none = ∑ e : E, x e * (I.verts e).card := by
    simp only [A, mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  constructor
  · rintro ⟨h0, h1, hR, hagg, hz0, hz1⟩
    refine ⟨h0, h1, fun r hr => ?_, fun e he => ?_⟩
    · rcases hr with hnone | ⟨v, hvR, rfl⟩
      · cases agg
        · simp at hnone
        · rw [Finset.mem_singleton.1 hnone, hmul_none]
          exact hagg rfl
      · rw [hmul_some v]; exact hR v hvR
    · rcases he with h0' | h1'
      · rw [h0', hz0 e h0']
      · rw [h1', hz1 e h1']
  · rintro ⟨h0, h1, hE, hfix⟩
    refine ⟨h0, h1, fun v hvR => ?_, fun hagg => ?_, fun e he => ?_, fun e he => ?_⟩
    · simpa only [hmul_some v, b] using hE (some v) (Or.inr ⟨v, hvR, rfl⟩)
    · rw [← hmul_none]
      exact hE none (Or.inl (by simp [hagg]))
    · simpa only [he] using hfix e (Or.inl he)
    · simpa only [he] using hfix e (Or.inr he)

/-- **Termination / progress lemma for Algorithm 1 (`main.tex:423-456`)**:
At any non-integral extreme point `z` of `shmPolytope R agg z₀`, if every hyperedge has size
`≤ ℓ` (`1 ≤ ℓ`), then either some remaining vertex row `v ∈ R` has `≤ ℓ` fractional incident
edges, or `agg = true` and at most `1` fractional variable remains (when `agg = false` is
accompanied by the invariant that `≤ 1` fractional variable remains). -/
private noncomputable def fracEdgeCard [Fintype E] (z : E → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : E => 0 < z e ∧ z e < 1).card

private theorem shm_exists_deletable_row [Fintype V] [Fintype E] [DecidableEq V]
    (I : IndexedSHM V E) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hsize : ∀ e, (I.verts e).card ≤ ℓ)
    (R : Finset V) (agg : Bool) (z₀ z : E → ℝ)
    [DecidablePred fun e : E => 0 < z e ∧ z e < 1]
    (hz : z ∈ (I.shmPolytope R agg z₀).extremePoints ℝ)
    (hfrac : ∃ e, 0 < z e ∧ z e < 1)
    (hagg_inv : agg = false →
      (Finset.univ.filter fun e : E => 0 < z e ∧ z e < 1).card ≤ 1) :
    (∃ v ∈ R, (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < z e ∧ z e < 1).card ≤ ℓ) ∨
      (agg = true ∧ (Finset.univ.filter fun e : E => 0 < z e ∧ z e < 1).card ≤ 1) := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hRbig, hagg_big⟩
  set F : Finset E := Finset.univ.filter fun e : E => 0 < z e ∧ z e < 1
  have hFne : F.Nonempty := by
    rcases hfrac with ⟨e, he⟩
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩⟩
  -- Set up matrix form via `shmPolytope_eq_box` and apply `card_fractional_le_finrank_tightRows`.
  let A : Matrix (Option V) E ℝ := Matrix.of fun r e =>
    match r with
    | some v => I.incidenceMatrix v e
    | none => ((I.verts e).card : ℝ)
  let b : Option V → ℝ := fun r =>
    match r with
    | some v => (I.cap v : ℝ)
    | none => ∑ v : V, (I.cap v : ℝ)
  let Erows : Finset (Option V) := (if agg then {none} else ∅) ∪ R.image some
  let fixed : Finset E := Finset.univ.filter fun e => z₀ e = 0 ∨ z₀ e = 1
  have hfixed : ∀ e ∈ fixed, z₀ e = 0 ∨ z₀ e = 1 := fun e he => (Finset.mem_filter.1 he).2
  have hz' : z ∈ ({x : E → ℝ | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
      (∀ i ∈ (∅ : Finset (Option V)), (A *ᵥ x) i ≤ b i) ∧
      (∀ i ∈ Erows, (A *ᵥ x) i = b i) ∧
      (∀ e ∈ fixed, x e = z₀ e)}).extremePoints ℝ := by
    rwa [← I.shmPolytope_eq_box R agg z₀]
  obtain ⟨_, hrank, hcard_le⟩ :=
    card_fractional_le_finrank_tightRows A b ∅ Erows fixed z₀ hfixed hz'
  -- Note that `T ⊆ Erows`, so `F.card ≤ Erows.card`.
  set T : Finset (Option V) := ((∅ : Finset (Option V)) ∪ Erows).filter fun i => (A *ᵥ z) i = b i
  have hrankF : F.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1)) := by
    have htrans : ∀ (S₁ S₂ : Finset E), S₁ = S₂ →
        S₂.card ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : T => fun j : S₂ => A i.1 j.1)) →
        S₁.card ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : T => fun j : S₁ => A i.1 j.1)) := by
      rintro _ _ rfl h; exact h
    exact htrans F _ (by ext e; simp [F]) hrank
  have hcardF : F.card ≤ T.card := by
    convert hcard_le using 1
    congr 1; ext e; simp [F]
  have hTsub : T ⊆ Erows := by
    intro i hi; simpa [T] using (Finset.mem_filter.1 hi).1
  -- Case 1: `agg = false`.
  cases hagg_val : agg
  · have hFle1 : F.card ≤ 1 := hagg_inv hagg_val
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hvR⟩
    · have hEempty : Erows = ∅ := by simp [Erows, hagg_val]
      have hT0 : T.card = 0 := Finset.card_eq_zero.2 (Finset.subset_empty.1 (hEempty ▸ hTsub))
      have hFpos : 0 < F.card := Finset.card_pos.2 hFne
      omega
    · have hFv := hRbig v hvR
      have hsub : (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < z e ∧ z e < 1) ⊆ F :=
        fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ e, (Finset.mem_filter.1 he).2.2⟩
      have hle := Finset.card_le_card hsub
      omega
  · -- Case 2: `agg = true`. Then `1 < F.card`.
    have hFgt1 : 1 < F.card := hagg_big hagg_val
    have hEcard : Erows.card = R.card + 1 := by
      simp only [Erows, hagg_val, ↓reduceIte, Finset.singleton_union]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective V)]
    have hFleR1 : F.card ≤ R.card + 1 :=
      hcardF.trans ((Finset.card_le_card hTsub).trans hEcard.le)
    -- Subcase 2a: `R = ∅`. Then `F.card ≤ 1`, contradicting `1 < F.card`.
    rcases R.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀R⟩
    · simp at hFleR1; omega
    -- Subcase 2b: `R` nonempty, so `ℓ + 1 ≤ F.card`.
    have hFge : ℓ + 1 ≤ F.card := by
      have hFv := hRbig v₀ hv₀R
      have hsub : (Finset.univ.filter fun e : E => v₀ ∈ I.verts e ∧ 0 < z e ∧ z e < 1) ⊆ F :=
        fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ e, (Finset.mem_filter.1 he).2.2⟩
      have hle := Finset.card_le_card hsub
      omega
    -- Split on `F.card = ℓ + 1` vs `ℓ + 2 ≤ F.card`.
    rcases (hFge.eq_or_lt) with hFeq | hFgt
    · -- Every `v ∈ R` must contain EVERY edge in `F`, so all rows `some v` (`v ∈ R`) on `F`
      -- are the all-ones vector `(fun _ => 1)`.
      have hall_in : ∀ v ∈ R, ∀ e ∈ F, v ∈ I.verts e := by
        intro v hv e he
        have hsub : (Finset.univ.filter fun e' : E => v ∈ I.verts e' ∧ 0 < z e' ∧ z e' < 1) ⊆ F :=
          fun e' he' => Finset.mem_filter.2 ⟨Finset.mem_univ e', (Finset.mem_filter.1 he').2.2⟩
        have hcard_ge : F.card ≤
            (Finset.univ.filter fun e' : E => v ∈ I.verts e' ∧ 0 < z e' ∧ z e' < 1).card := by
          have := hRbig v hv; omega
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_ge
        exact (Finset.mem_filter.1 (heq.symm ▸ he)).2.1
      -- Check `ℓ = 1` vs `2 ≤ ℓ`:
      rcases (hℓ.eq_or_lt) with rfl | hℓge2
      · -- `ℓ = 1`, `F.card = 2`. Every `e ∈ F` has `|e| = 1`, so `A none` is also `fun _ => 1`.
        have hcard1 : ∀ e ∈ F, (I.verts e).card = 1 := fun e _ =>
          le_antisymm (hsize e) (Finset.card_pos.2 (I.nonempty_verts e))
        have hsub_span : Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1) ≤
            Submodule.span ℝ ({(fun _ : F => (1 : ℝ))} : Set (F → ℝ)) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨⟨i, hiT⟩, rfl⟩
          have hiE := hTsub hiT
          simp only [Erows, hagg_val, ↓reduceIte, Finset.singleton_union, Finset.mem_insert,
            Finset.mem_image] at hiE
          rcases hiE with rfl | ⟨v, hvR, rfl⟩
          · refine Submodule.subset_span ?_
            simp only [Set.mem_singleton_iff]
            ext ⟨e, he⟩
            simp [A, hcard1 e he]
          · refine Submodule.subset_span ?_
            simp only [Set.mem_singleton_iff]
            ext ⟨e, he⟩
            simp [A, incidenceMatrix, hall_in v hvR e he]
        have hdim_le : Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1)) ≤ 1 := by
          refine (Submodule.finrank_mono hsub_span).trans ?_
          simpa using finrank_span_le_card (R := ℝ) ({(fun _ : F => (1 : ℝ))} : Set (F → ℝ))
        omega
      · -- `2 ≤ ℓ`, `F.card = ℓ + 1 ≥ 3`. Every row in `T` is either `fun _ => 1` (`some v`)
        -- or `fun j => (I.verts j.1).card` (`none`), so span dimension is `≤ 2 < 3 ≤ F.card`.
        let v1 : F → ℝ := fun _ => 1
        let v2 : F → ℝ := fun j => ((I.verts j.1).card : ℝ)
        have hsub_span : Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1) ≤
            Submodule.span ℝ ({v1, v2} : Set (F → ℝ)) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨⟨i, hiT⟩, rfl⟩
          have hiE := hTsub hiT
          simp only [Erows, hagg_val, ↓reduceIte, Finset.singleton_union, Finset.mem_insert,
            Finset.mem_image] at hiE
          rcases hiE with rfl | ⟨v, hvR, rfl⟩
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          · refine Submodule.subset_span (Set.mem_insert_iff.2 (Or.inl ?_))
            ext ⟨e, he⟩
            simp [v1, A, incidenceMatrix, hall_in v hvR e he]
        have hdim_le : Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun i : T => fun j : F => A i.1 j.1)) ≤ 2 := by
          refine (Submodule.finrank_mono hsub_span).trans ?_
          have hcard2 : ({v1, v2} : Set (F → ℝ)).toFinset.card ≤ 2 := by
            simpa using Finset.card_le_two (a := v1) (b := v2)
          exact (finrank_span_le_card (R := ℝ) ({v1, v2} : Set (F → ℝ))).trans
            (by simpa [Set.toFinset_card] using hcard2)
        omega
    · -- `ℓ + 2 ≤ F.card`: double-counting / credit argument (`main.tex:453`).
      -- Every `e ∈ F` belongs to at most `|I.verts e| ≤ ℓ` vertices in `R`, while every `v ∈ R`
      -- is incident to at least `ℓ + 1` edges in `F`.
      have hdouble : R.card * (ℓ + 1) ≤ F.card * ℓ := by
        calc
          R.card * (ℓ + 1) = ∑ _v ∈ R, (ℓ + 1) := by simp
          _ ≤ ∑ v ∈ R, (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < z e ∧ z e < 1).card :=
              Finset.sum_le_sum fun v hv => hRbig v hv
          _ = ∑ v ∈ R, ∑ e ∈ F, if v ∈ I.verts e then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have heq : (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < z e ∧ z e < 1) =
                  F.filter fun e : E => v ∈ I.verts e := by
                ext e; simp [F, and_comm]
              rw [heq, Finset.card_filter]
          _ = ∑ e ∈ F, ∑ v ∈ R, if v ∈ I.verts e then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ e ∈ F, ℓ := Finset.sum_le_sum fun e _ => by
              rw [← Finset.card_filter]
              exact (Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2).trans (hsize e)
          _ = F.card * ℓ := by simp
      -- From `R.card * (ℓ + 1) ≤ F.card * ℓ`, `F.card ≤ R.card + 1`, and `ℓ + 2 ≤ F.card`,
      -- we get `(F.card - 1) * (ℓ + 1) ≤ R.card * (ℓ + 1) ≤ F.card * ℓ`, so `F.card ≤ ℓ + 1`!
      have h1 : (F.card - 1) * (ℓ + 1) ≤ R.card * (ℓ + 1) :=
        Nat.mul_le_mul_right (ℓ + 1) (by omega)
      have h2 : (F.card - 1) * (ℓ + 1) ≤ F.card * ℓ := h1.trans hdouble
      have h3 : F.card * ℓ + F.card = (F.card - 1) * (ℓ + 1) + (ℓ + 1) := by
        have hF1 : 1 ≤ F.card := by omega
        zify [hF1]
        ring
      omega

private theorem integral_sum_card_le_of_lt [Fintype V] [Fintype E]
    (I : IndexedSHM V E) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {z : E → ℝ}
    (hz01 : ∀ e, z e = 0 ∨ z e = 1)
    (hlt : ∑ e : E, z e * (I.verts e).card < ∑ v : V, (I.cap v : ℝ) + (ℓ : ℝ)) :
    ∑ e : E, z e * (I.verts e).card ≤ ∑ v : V, (I.cap v : ℝ) + ((ℓ - 1 : ℕ) : ℝ) := by
  classical
  let N : ℕ := ∑ e ∈ Finset.univ.filter (fun e : E => z e = 1), (I.verts e).card
  let Q : ℕ := ∑ v : V, I.cap v
  have hN : ∑ e : E, z e * (I.verts e).card = (N : ℝ) := by
    simp only [N, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hz01 e with h0 | h1
    · simp [h0]
    · simp [h1]
  have hQ : ∑ v : V, (I.cap v : ℝ) = (Q : ℝ) := by simp [Q]
  rw [hN, hQ] at hlt ⊢
  have hltN : N < Q + ℓ := by
    have : (N : ℝ) < ((Q + ℓ : ℕ) : ℝ) := by simpa [Nat.cast_add] using hlt
    exact_mod_cast this
  have hleN : N ≤ Q + (ℓ - 1) := by omega
  have : (N : ℝ) ≤ ((Q + (ℓ - 1) : ℕ) : ℝ) := by exact_mod_cast hleN
  simpa [Nat.cast_add] using this

/-- **Algorithm 1 iterative rounding loop (`alg:shm`, `main.tex:385-402`)** on a saturated
indexed SHM instance: starting from a saturated extreme point `x*`, executes at most
`Fintype.card V + 1` `SHMAlgStep` steps to reach an integral vector `z` satisfying the capacity
and aggregate-capacity bounds. -/
private theorem shm_iterative_rounding_loop [Fintype V] [Fintype E]
    (I : IndexedSHM V E) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hsize : ∀ e, (I.verts e).card ≤ ℓ)
    (xstar : E → ℝ) :
    ∀ (k : ℕ) (s : SHMAlgState V E),
      s.remRows.card + (if s.hasAgg then 1 else 0) = k →
      s.vec ∈ (I.shmPolytope s.remRows s.hasAgg s.vec).extremePoints ℝ →
      (∀ e, xstar e = 0 → s.vec e = 0) →
      (∀ e, xstar e = 1 → s.vec e = 1) →
      (∑ v : V, (I.cap v : ℝ) ≤ ∑ e : E, s.vec e * (I.verts e).card) →
      (∀ v ∉ s.remRows, ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
        (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
        |I.vertexLoad y v - I.cap v| ≤ (ℓ - 1 : ℕ)) →
      (s.hasAgg = false →
        fracEdgeCard s.vec ≤ 1 ∧
        ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
          (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
          ∑ e : E, y e * (I.verts e).card < ∑ v : V, (I.cap v : ℝ) + (ℓ : ℝ)) →
      ∃ (sEnd : SHMAlgState V E) (steps : ℕ), steps ≤ k ∧ I.SHMAlgTrace ℓ steps s sEnd ∧
        (∀ e, sEnd.vec e = 0 ∨ sEnd.vec e = 1) ∧
        (∀ e, xstar e = 0 → sEnd.vec e = 0) ∧ (∀ e, xstar e = 1 → sEnd.vec e = 1) ∧
        (∀ v, |I.vertexLoad sEnd.vec v - I.cap v| ≤ (ℓ - 1 : ℕ)) ∧
        (∑ v : V, (I.cap v : ℝ) ≤ ∑ e : E, sEnd.vec e * (I.verts e).card) ∧
        (∑ e : E, sEnd.vec e * (I.verts e).card ≤ ∑ v : V, (I.cap v : ℝ) + (ℓ - 1 : ℕ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hk hsExt hx0 hx1 haggLo hdel haggDel
    have hR0 : s.remRows = ∅ := Finset.card_eq_zero.1 (by omega)
    have hAgg0 : s.hasAgg = false := by cases h : s.hasAgg <;> simp [h] at hk ⊢
    have hint : ∀ e, s.vec e = 0 ∨ s.vec e = 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨e, he0, he1⟩ := hnot
      have he01 : 0 < s.vec e ∧ s.vec e < 1 :=
        ⟨lt_of_le_of_ne (hsExt.1.1 e) (Ne.symm he0), lt_of_le_of_ne (hsExt.1.2.1 e) he1⟩
      have hdel_ex := I.shm_exists_deletable_row ℓ hℓ hsize s.remRows s.hasAgg s.vec s.vec
        hsExt ⟨e, he01⟩ (fun h => (haggDel h).1)
      rcases hdel_ex with ⟨v, hvR, _⟩ | ⟨hAggT, _⟩
      · rw [hR0] at hvR; exact Finset.notMem_empty v hvR
      · rw [hAgg0] at hAggT; exact Bool.false_ne_true hAggT
    refine ⟨s, 0, le_rfl, rfl, hint, hx0, hx1, fun v => ?_, haggLo, ?_⟩
    · exact hdel v (by simp [hR0]) s.vec (fun e => ⟨hsExt.1.1 e, hsExt.1.2.1 e⟩)
        (fun _ h => h) (fun _ h => h)
    · exact I.integral_sum_card_le_of_lt ℓ hℓ hint ((haggDel hAgg0).2 s.vec
        (fun e => ⟨hsExt.1.1 e, hsExt.1.2.1 e⟩) (fun _ h => h) (fun _ h => h))
  | succ k ih =>
    intro s hk hsExt hx0 hx1 haggLo hdel haggDel
    by_cases hint : ∀ e, s.vec e = 0 ∨ s.vec e = 1
    · refine ⟨s, 0, Nat.zero_le _, rfl, hint, hx0, hx1, fun v => ?_, haggLo, ?_⟩
      · by_cases hvR : v ∈ s.remRows
        · rw [hsExt.1.2.2.1 v hvR, sub_self, abs_zero]; exact Nat.cast_nonneg _
        · exact hdel v hvR s.vec (fun e => ⟨hsExt.1.1 e, hsExt.1.2.1 e⟩)
            (fun _ h => h) (fun _ h => h)
      · cases hAggV : s.hasAgg
        · exact I.integral_sum_card_le_of_lt ℓ hℓ hint ((haggDel hAggV).2 s.vec
            (fun e => ⟨hsExt.1.1 e, hsExt.1.2.1 e⟩) (fun _ h => h) (fun _ h => h))
        · rw [hsExt.1.2.2.2.1 hAggV]
          linarith [Nat.cast_nonneg (α := ℝ) (ℓ - 1)]
    · push Not at hint
      obtain ⟨e₀, he₀0, he₀1⟩ := hint
      have hfrac : ∃ e, 0 < s.vec e ∧ s.vec e < 1 :=
        ⟨e₀, lt_of_le_of_ne (hsExt.1.1 e₀) (Ne.symm he₀0), lt_of_le_of_ne (hsExt.1.2.1 e₀) he₀1⟩
      have hdel_ex := I.shm_exists_deletable_row ℓ hℓ hsize s.remRows s.hasAgg s.vec s.vec
        hsExt hfrac (fun h => (haggDel h).1)
      have hbound_vertex : ∀ v ∈ s.remRows,
          (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < s.vec e ∧ s.vec e < 1).card ≤ ℓ →
          ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
            (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
            |I.vertexLoad y v - I.cap v| ≤ (ℓ - 1 : ℕ) := by
        intro v hvR hFvle y hy01 hy0 hy1
        set Fv : Finset E := Finset.univ.filter fun e : E =>
          v ∈ I.verts e ∧ 0 < s.vec e ∧ s.vec e < 1
        set Iv : Finset E := Finset.univ.filter fun e : E => v ∈ I.verts e ∧ s.vec e = 1
        have hdisj : Disjoint Fv Iv := Finset.disjoint_filter.2 fun e _ h1 h2 => by linarith
        have hsplit (u : E → ℝ) (hu0 : ∀ e, s.vec e = 0 → u e = 0)
            (hu1 : ∀ e, s.vec e = 1 → u e = 1) :
            I.vertexLoad u v = (Iv.card : ℝ) + ∑ e ∈ Fv, u e := by
          rw [I.vertexLoad_eq_sum]
          have hsub : (Fv ∪ Iv) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_union hdisj, add_comm]
            congr 1
            · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
              refine Finset.sum_congr rfl fun e he => ?_
              have he' := (Finset.mem_filter.1 he).2
              simp [he'.1, hu1 e he'.2]
            · refine Finset.sum_congr rfl fun e he => ?_
              simp [(Finset.mem_filter.1 he).2.1]
          · intro e _ hnot
            split_ifs with hve
            · have h0 : s.vec e = 0 := by
                by_contra hne0
                have hgt0 : 0 < s.vec e := lt_of_le_of_ne (hsExt.1.1 e) (Ne.symm hne0)
                by_cases h1 : s.vec e = 1
                · exact hnot (Finset.mem_union_right _
                    (Finset.mem_filter.2 ⟨Finset.mem_univ e, hve, h1⟩))
                · have hlt1 : s.vec e < 1 := lt_of_le_of_ne (hsExt.1.2.1 e) h1
                  exact hnot (Finset.mem_union_left _
                    (Finset.mem_filter.2 ⟨Finset.mem_univ e, hve, hgt0, hlt1⟩))
              exact hu0 e h0
            · rfl
        have hsz : I.vertexLoad s.vec v = (Iv.card : ℝ) + ∑ e ∈ Fv, s.vec e :=
          hsplit s.vec (fun _ h => h) (fun _ h => h)
        have hsy : I.vertexLoad y v = (Iv.card : ℝ) + ∑ e ∈ Fv, y e := hsplit y hy0 hy1
        have htight : I.vertexLoad s.vec v = I.cap v := hsExt.1.2.2.1 v hvR
        rcases Fv.eq_empty_or_nonempty with hFve | hFvne
        · rw [hFve, Finset.sum_empty, add_zero] at hsz hsy
          rw [hsy, ← hsz, htight, sub_self, abs_zero]
          exact Nat.cast_nonneg _
        · have hsum_pos : 0 < ∑ e ∈ Fv, s.vec e :=
            Finset.sum_pos (fun e he => (Finset.mem_filter.1 he).2.2.1) hFvne
          have hsum_lt : ∑ e ∈ Fv, s.vec e < (Fv.card : ℝ) := by
            calc
              ∑ e ∈ Fv, s.vec e < ∑ _e ∈ Fv, (1 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty hFvne fun e he => (Finset.mem_filter.1 he).2.2.2
              _ = (Fv.card : ℝ) := by simp
          have hIv_lt : Iv.card < I.cap v := by
            have : (Iv.card : ℝ) < (I.cap v : ℝ) := by linarith
            exact_mod_cast this
          have hdiff_eq : ∑ e ∈ Fv, s.vec e = ((I.cap v - Iv.card : ℕ) : ℝ) := by
            rw [Nat.cast_sub hIv_lt.le]; linarith
          have hnat_ge1 : 1 ≤ I.cap v - Iv.card := by omega
          have hnat_le : I.cap v - Iv.card ≤ Fv.card - 1 := by
            have hlt_nat : I.cap v - Iv.card < Fv.card := by
              have : ((I.cap v - Iv.card : ℕ) : ℝ) < (Fv.card : ℝ) := hdiff_eq ▸ hsum_lt
              exact_mod_cast this
            omega
          have hy_ge0 : 0 ≤ ∑ e ∈ Fv, y e := Finset.sum_nonneg fun e _ => (hy01 e).1
          have hy_le : ∑ e ∈ Fv, y e ≤ (Fv.card : ℝ) := by
            calc
              ∑ e ∈ Fv, y e ≤ ∑ _e ∈ Fv, (1 : ℝ) := Finset.sum_le_sum fun e _ => (hy01 e).2
              _ = (Fv.card : ℝ) := by simp
          have hFv_real : (Fv.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hFvle
          have h1r : (1 : ℝ) ≤ ∑ e ∈ Fv, s.vec e := by
            rw [hdiff_eq]; exact_mod_cast hnat_ge1
          have h2r : ∑ e ∈ Fv, s.vec e ≤ (Fv.card : ℝ) - 1 := by
            rw [hdiff_eq]
            have hFv1 : 1 ≤ Fv.card := Finset.card_pos.2 hFvne
            have : ((I.cap v - Iv.card : ℕ) : ℝ) ≤ ((Fv.card - 1 : ℕ) : ℝ) := by
              exact_mod_cast hnat_le
            rwa [Nat.cast_sub hFv1, Nat.cast_one] at this
          rw [Nat.cast_sub hℓ, Nat.cast_one, abs_le]
          constructor <;> linarith
      have hstep : ∀ (R' : Finset V) (agg' : Bool),
          R' ⊆ s.remRows → (agg' = true → s.hasAgg = true) →
          ((∃ v ∈ s.remRows,
              (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < s.vec e ∧ s.vec e < 1).card ≤ ℓ ∧
              R' = s.remRows.erase v ∧ agg' = s.hasAgg) ∨
            ((∀ v ∈ s.remRows,
              ℓ < (Finset.univ.filter fun e : E =>
                v ∈ I.verts e ∧ 0 < s.vec e ∧ s.vec e < 1).card) ∧
              s.hasAgg = true ∧
              (Finset.univ.filter fun e : E => 0 < s.vec e ∧ s.vec e < 1).card ≤ 1 ∧
              R' = s.remRows ∧ agg' = false)) →
          R'.card + (if agg' then 1 else 0) = k →
          (∀ v ∉ R', ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
            (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
            |I.vertexLoad y v - I.cap v| ≤ (ℓ - 1 : ℕ)) →
          (agg' = false →
            (Finset.univ.filter fun e : E => 0 < s.vec e ∧ s.vec e < 1).card ≤ 1 ∧
            ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
              (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
              ∑ e : E, y e * (I.verts e).card < ∑ v : V, (I.cap v : ℝ) + (ℓ : ℝ)) →
          ∃ (sEnd : SHMAlgState V E) (steps : ℕ), steps ≤ k + 1 ∧ I.SHMAlgTrace ℓ steps s sEnd ∧
            (∀ e, sEnd.vec e = 0 ∨ sEnd.vec e = 1) ∧
            (∀ e, xstar e = 0 → sEnd.vec e = 0) ∧ (∀ e, xstar e = 1 → sEnd.vec e = 1) ∧
            (∀ v, |I.vertexLoad sEnd.vec v - I.cap v| ≤ (ℓ - 1 : ℕ)) ∧
            (∑ v : V, (I.cap v : ℝ) ≤ ∑ e : E, sEnd.vec e * (I.verts e).card) ∧
            (∑ e : E, sEnd.vec e * (I.verts e).card ≤ ∑ v : V, (I.cap v : ℝ) + (ℓ - 1 : ℕ)) := by
        intro R' agg' hR'sub hagg'imp hbranch hk' hdel' haggDel'
        have hs_mem : s.vec ∈ I.shmPolytope R' agg' s.vec :=
          ⟨hsExt.1.1, hsExt.1.2.1, fun v hv => hsExt.1.2.2.1 v (hR'sub hv),
            fun h => hsExt.1.2.2.2.1 (hagg'imp h), fun _ h => h, fun _ h => h⟩
        have hcomp : IsCompact (I.shmPolytope R' agg' s.vec) := by
          rw [I.shmPolytope_eq_box R' agg' s.vec]
          exact isCompact_box_polyhedron _ _ _ _ _ _
        obtain ⟨z', hz'ext, hz'max⟩ :=
          exists_extremePoint_isMaxOn hcomp ⟨s.vec, hs_mem⟩ (fun e => ((I.verts e).card : ℝ))
        have hz'0 : ∀ e, s.vec e = 0 → z' e = 0 := hz'ext.1.2.2.2.2.1
        have hz'1 : ∀ e, s.vec e = 1 → z' e = 1 := hz'ext.1.2.2.2.2.2
        have hz'ext_self : z' ∈ (I.shmPolytope R' agg' z').extremePoints ℝ := by
          refine ⟨⟨hz'ext.1.1, hz'ext.1.2.1, hz'ext.1.2.2.1, hz'ext.1.2.2.2.1,
            fun _ h => h, fun _ h => h⟩, fun a ha b hb hseg => ?_⟩
          have hsub : I.shmPolytope R' agg' z' ⊆ I.shmPolytope R' agg' s.vec := fun x hx =>
            ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
              fun e he => hx.2.2.2.2.1 e (hz'0 e he), fun e he => hx.2.2.2.2.2 e (hz'1 e he)⟩
          exact hz'ext.2 (hsub ha) (hsub hb) hseg
        have hcomm (u : E → ℝ) : ∑ e : E, ((I.verts e).card : ℝ) * u e =
            ∑ e : E, u e * (I.verts e).card :=
          Finset.sum_congr rfl fun e _ => mul_comm _ _
        have hmax_obj : ∀ y ∈ I.shmPolytope R' agg' s.vec,
            ∑ e : E, y e * (I.verts e).card ≤ ∑ e : E, z' e * (I.verts e).card := fun y hy => by
          have hle := hz'max y hy
          simp only [dotProduct] at hle
          rwa [hcomm y, hcomm z'] at hle
        have haggLo' : ∑ v : V, (I.cap v : ℝ) ≤ ∑ e : E, z' e * (I.verts e).card :=
          haggLo.trans (hmax_obj s.vec hs_mem)
        have hdel_next : ∀ v ∉ R', ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
            (∀ e, z' e = 0 → y e = 0) → (∀ e, z' e = 1 → y e = 1) →
            |I.vertexLoad y v - I.cap v| ≤ (ℓ - 1 : ℕ) :=
          fun v hv y hy01 hy0 hy1 =>
            hdel' v hv y hy01 (fun e he => hy0 e (hz'0 e he)) (fun e he => hy1 e (hz'1 e he))
        have haggDel_next : agg' = false →
            (Finset.univ.filter fun e : E => 0 < z' e ∧ z' e < 1).card ≤ 1 ∧
            ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
              (∀ e, z' e = 0 → y e = 0) → (∀ e, z' e = 1 → y e = 1) →
              ∑ e : E, y e * (I.verts e).card < ∑ v : V, (I.cap v : ℝ) + (ℓ : ℝ) := by
          intro haggF
          obtain ⟨hfrac1, haggBnd⟩ := haggDel' haggF
          refine ⟨(Finset.card_le_card fun e he => ?_).trans hfrac1, fun y hy01 hy0 hy1 =>
            haggBnd y hy01 (fun e he => hy0 e (hz'0 e he)) (fun e he => hy1 e (hz'1 e he))⟩
          have he' := (Finset.mem_filter.1 he).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_, ?_⟩
          · refine lt_of_le_of_ne (hsExt.1.1 e) fun h0 => ?_
            linarith [hz'0 e h0.symm]
          · refine lt_of_le_of_ne (hsExt.1.2.1 e) fun h1 => ?_
            linarith [hz'1 e h1]
        have hstep1 : I.SHMAlgStep ℓ s ⟨R', agg', z'⟩ := ⟨hfrac, hbranch, hz'ext, hmax_obj⟩
        obtain ⟨sEnd, steps, hsteps, htr, hz01, hzx0, hzx1, hzv, hza1, hza2⟩ :=
          ih ⟨R', agg', z'⟩ hk' hz'ext_self
            (fun e he => hz'0 e (hx0 e he)) (fun e he => hz'1 e (hx1 e he))
            haggLo' hdel_next haggDel_next
        exact ⟨sEnd, steps + 1, by omega, ⟨⟨R', agg', z'⟩, hstep1, htr⟩,
          hz01, hzx0, hzx1, hzv, hza1, hza2⟩
      -- Dispatch on Algorithm 1's `if` / `else if` condition.
      by_cases hrow : ∃ v ∈ s.remRows,
          (Finset.univ.filter fun e : E => v ∈ I.verts e ∧ 0 < s.vec e ∧ s.vec e < 1).card ≤ ℓ
      · obtain ⟨v, hvR, hFvle⟩ := hrow
        refine hstep (s.remRows.erase v) s.hasAgg (Finset.erase_subset v s.remRows) (fun h => h)
          (Or.inl ⟨v, hvR, hFvle, rfl, rfl⟩)
          (by have := Finset.card_erase_add_one hvR; omega) ?_ haggDel
        intro w hw
        by_cases hwv : w = v
        · subst hwv; exact hbound_vertex w hvR hFvle
        · exact hdel w (fun h => hw (Finset.mem_erase.2 ⟨hwv, h⟩))
      · have hnoRow : ∀ v ∈ s.remRows,
            ℓ < (Finset.univ.filter fun e : E =>
              v ∈ I.verts e ∧ 0 < s.vec e ∧ s.vec e < 1).card := by
          intro v hvR
          by_contra hle; exact hrow ⟨v, hvR, Nat.le_of_not_lt hle⟩
        rcases hdel_ex with ⟨v, hvR, hFvle⟩ | ⟨hAggT, hF1⟩
        · exact absurd ⟨v, hvR, hFvle⟩ hrow
        · refine hstep s.remRows false Finset.Subset.rfl (fun h => Bool.false_ne_true h |>.elim)
            (Or.inr ⟨hnoRow, hAggT, hF1, rfl, rfl⟩)
            (by simp [hAggT] at hk ⊢; omega) hdel ?_
          intro _
          refine ⟨hF1, fun y hy01 hy0 hy1 => ?_⟩
          set F : Finset E := Finset.univ.filter fun e : E => 0 < s.vec e ∧ s.vec e < 1
          have hFne : F.Nonempty := by
            rcases hfrac with ⟨e, he⟩
            exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩⟩
          have hFcard1 : F.card = 1 := le_antisymm hF1 (Finset.card_pos.2 hFne)
          obtain ⟨ef, hFeq⟩ := Finset.card_eq_one.1 hFcard1
          have hef : 0 < s.vec ef ∧ s.vec ef < 1 := by
            have : ef ∈ F := hFeq.symm ▸ Finset.mem_singleton_self ef
            exact (Finset.mem_filter.1 this).2
          have hother : ∀ e : E, e ≠ ef → y e = s.vec e := by
            intro e hne
            have hnotF : e ∉ F := by simp [hFeq, hne]
            have h01 : s.vec e = 0 ∨ s.vec e = 1 := by
              by_contra hnot
              push Not at hnot
              exact hnotF (Finset.mem_filter.2 ⟨Finset.mem_univ e,
                lt_of_le_of_ne (hsExt.1.1 e) (Ne.symm hnot.1),
                lt_of_le_of_ne (hsExt.1.2.1 e) hnot.2⟩)
            rcases h01 with h0 | h1
            · rw [h0, hy0 e h0]
            · rw [h1, hy1 e h1]
          have hdiff : ∑ e : E, y e * (I.verts e).card - ∑ e : E, s.vec e * (I.verts e).card =
              (y ef - s.vec ef) * (I.verts ef).card := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ef]
            · ring
            · intro e _ hne; rw [hother e hne, sub_self]
            · intro h; exact absurd (Finset.mem_univ ef) h
          have hcard_pos : (0 : ℝ) < ((I.verts ef).card : ℝ) := by
            exact_mod_cast Finset.card_pos.2 (I.nonempty_verts ef)
          have hcard_le : ((I.verts ef).card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hsize ef
          have hlt1 : (y ef - s.vec ef) * ((I.verts ef).card : ℝ) < ((I.verts ef).card : ℝ) := by
            nlinarith [(hy01 ef).2, hef.1]
          have haggEq : ∑ e : E, s.vec e * (I.verts e).card = ∑ v : V, (I.cap v : ℝ) :=
            hsExt.1.2.2.2.1 hAggT
          linarith

/-! ### Claim 1 (`claim:hyp-saturated`, `main.tex:336-350`): Dummy Singleton Edges -/

/-- Preference order on `E ⊕ (w : V) × Fin (I.cap w)` placing all original hyperedges strictly
above all dummy singleton edges, and ordering dummy edges `e_v^0 ≻_v ... ≻_v e_v^{q(v)-1}`
(`main.tex:343`). -/
def addDummyPref (I : IndexedSHM V E) (v : V) :
    WeakPref (E ⊕ (w : V) × Fin (I.cap w)) where
  ge a b :=
    match a, b with
    | Sum.inl e₁, Sum.inl e₂ => (I.pref v).ge e₁ e₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => False
    | Sum.inr d₁, Sum.inr d₂ => d₁.2.val ≤ d₂.2.val
  refl a := by cases a with | inl e => exact (I.pref v).refl e | inr _ => exact le_rfl
  trans := fun {a b c} hab hbc => by
    cases a <;> cases b <;> cases c <;> simp_all only
    · exact (I.pref v).trans hab hbc
    · exact le_trans hab hbc
  total a b := by
    cases a <;> cases b <;> simp only [true_or, or_true]
    · exact (I.pref v).total _ _
    · exact le_total _ _

/-- **Claim 1 construction (`claim:hyp-saturated`, `main.tex:343`)**: augment `I` with `q(v)`
singleton dummy hyperedges `e_v^1, ..., e_v^{q(v)}` for each `v : V`, strictly worst for `v`. -/
def addDummyEdges (I : IndexedSHM V E) : IndexedSHM V (E ⊕ (w : V) × Fin (I.cap w)) where
  verts
    | Sum.inl e => I.verts e
    | Sum.inr ⟨w, _⟩ => {w}
  nonempty_verts
    | Sum.inl e => I.nonempty_verts e
    | Sum.inr ⟨w, _⟩ => Finset.singleton_nonempty w
  cap := I.cap
  pref := I.addDummyPref

/-- **Claim 1, Part 1 (`claim:hyp-saturated`, `main.tex:345`)**: every fractional stable matching
of `I.addDummyEdges` saturates every vertex `v`. -/
theorem addDummyEdges_all_saturated [Fintype V] [Fintype E] (I : IndexedSHM V E)
    {M : E ⊕ (w : V) × Fin (I.cap w) → ℝ}
    (hM : I.addDummyEdges.IsFractionalMatching M) (hstab : I.addDummyEdges.IsStable M)
    (v : V) : I.addDummyEdges.vertexLoad M v = I.cap v := by
  classical
  refine le_antisymm (hM.2 v) ?_
  by_contra hlt
  push Not at hlt
  have hsum_le : ∑ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) ≤ I.addDummyEdges.vertexLoad M v := by
    rw [I.addDummyEdges.vertexLoad_eq_sum, Fintype.sum_sum_type]
    have h1 : 0 ≤ ∑ e : E, if v ∈ I.verts e then M (Sum.inl e) else 0 :=
      Finset.sum_nonneg fun e _ => by split_ifs <;> [exact (hM.1 (Sum.inl e)).1; exact le_rfl]
    have h2 : ∑ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) ≤
        ∑ d : (w : V) × Fin (I.cap w), if v ∈ ({d.1} : Finset V) then M (Sum.inr d) else 0 := by
      rw [Fintype.sum_sigma]
      have hsingle : ∑ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) =
          ∑ j : Fin (I.cap v), if v ∈ ({v} : Finset V) then M (Sum.inr ⟨v, j⟩) else 0 := by
        simp
      rw [hsingle]
      exact Finset.single_le_sum (f := fun w => ∑ j : Fin (I.cap w),
        if v ∈ ({w} : Finset V) then M (Sum.inr ⟨w, j⟩) else 0)
        (fun w _ => Finset.sum_nonneg fun j _ => by
          split_ifs <;> [exact (hM.1 (Sum.inr ⟨w, j⟩)).1; exact le_rfl])
        (Finset.mem_univ v)
    change ∑ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) ≤
      (∑ e : E, if v ∈ I.verts e then M (Sum.inl e) else 0) +
      ∑ d : (w : V) × Fin (I.cap w), if v ∈ ({d.1} : Finset V) then M (Sum.inr d) else 0
    linarith
  have hex : ∃ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) < 1 := by
    by_contra hall
    push Not at hall
    have hge : (I.cap v : ℝ) ≤ ∑ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) := by
      calc
        (I.cap v : ℝ) = ∑ _j : Fin (I.cap v), (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin (I.cap v), M (Sum.inr ⟨v, j⟩) := Finset.sum_le_sum fun j _ => hall j
    linarith
  obtain ⟨j, hjlt⟩ := hex
  refine hstab (Sum.inr ⟨v, j⟩) ⟨hjlt, fun u hu => ?_⟩
  have huv : u = v := Finset.mem_singleton.1 hu
  subst huv
  exact Or.inl hlt

/-- **Claim 1, Part 2 (`claim:hyp-saturated`, `main.tex:347-349`)**: deleting all dummy singleton
edges from a `q'`-stable (fractional or integral) matching `M'` of `I.addDummyEdges` produces a
`q'`-stable matching on `I`. -/
theorem isStable_restrict_of_addDummyEdges [Fintype V] [Fintype E] (I : IndexedSHM V E)
    (q' : V → ℕ) {M' : E ⊕ (w : V) × Fin (I.cap w) → ℝ}
    (hM' : (I.addDummyEdges.withCap q').IsFractionalMatching M')
    (hstab' : (I.addDummyEdges.withCap q').IsStable M') :
    let M : E → ℝ := fun e => M' (Sum.inl e)
    (I.withCap q').IsFractionalMatching M ∧ (I.withCap q').IsStable M := by
  classical
  intro M
  have hload_eq (v : V) : I.addDummyEdges.vertexLoad M' v =
      I.vertexLoad M v + ∑ j : Fin (I.cap v), M' (Sum.inr ⟨v, j⟩) := by
    rw [I.addDummyEdges.vertexLoad_eq_sum, I.vertexLoad_eq_sum, Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single v]
    · simp [addDummyEdges]
    · intro w _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [addDummyEdges, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hfeas : (I.withCap q').IsFractionalMatching M := by
    refine ⟨fun e => hM'.1 (Sum.inl e), fun v => ?_⟩
    have hnonneg : 0 ≤ ∑ j : Fin (I.cap v), M' (Sum.inr ⟨v, j⟩) :=
      Finset.sum_nonneg fun j _ => (hM'.1 (Sum.inr ⟨v, j⟩)).1
    have hcap' : I.addDummyEdges.vertexLoad M' v ≤ q' v := hM'.2 v
    change I.vertexLoad M v ≤ q' v
    linarith [hload_eq v]
  refine ⟨hfeas, fun e ⟨helt, hblock⟩ => ?_⟩
  have hnot := hstab' (Sum.inl e)
  simp only [IsBlockedBy, withCap, addDummyEdges, not_and, not_forall, not_or, not_lt,
    not_exists] at hnot
  obtain ⟨v, hve, hsat', hpref'⟩ := hnot helt
  have hdummy_zero : ∀ j : Fin (I.cap v), M' (Sum.inr ⟨v, j⟩) = 0 := by
    intro j
    refine le_antisymm ?_ (hM'.1 (Sum.inr ⟨v, j⟩)).1
    by_contra hpos
    push Not at hpos
    exact hpref' (Sum.inr ⟨v, j⟩) (Finset.mem_singleton_self v) hpos
      (((I.addDummyPref v).gt_iff _ _).2 ⟨trivial, id⟩)
  have hload_same : I.vertexLoad M v = I.addDummyEdges.vertexLoad M' v := by
    rw [hload_eq v, Finset.sum_eq_zero (fun j _ => hdummy_zero j), add_zero]
  rcases hblock v hve with hunsat | ⟨f, hvf, hMf, hgt⟩
  · change I.vertexLoad M v < (q' v : ℝ) at hunsat
    change (q' v : ℝ) ≤ I.addDummyEdges.vertexLoad M' v at hsat'
    linarith
  · exact hpref' (Sum.inl f) hvf hMf
      (((I.addDummyPref v).gt_iff _ _).2 (((I.pref v).gt_iff e f).1 hgt))

/-- **Algorithm 1 end-to-end theorem on `IndexedSHM` (`main.tex:408-458`)**: given any
`IndexedSHM V E` with hyperedge sizes `≤ ℓ` (`1 ≤ ℓ`), Algorithm 1 executes in at most
`Fintype.card V + 1` iterations on the tie-broken dummy-augmented instance and returns modified
capacities `q'` and an integral `q'`-stable matching `M` satisfying
`|q'(v) - q(v)| ≤ ℓ - 1` and `∑ q(v) ≤ ∑ q'(v) ≤ ∑ q(v) + ℓ - 1`. -/
theorem algorithm1_near_feasible [Fintype V] [Fintype E] (I : IndexedSHM V E)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hsize : ∀ e, (I.verts e).card ≤ ℓ) :
    ∃ (q' : V → ℕ) (M : E → ℝ),
      (I.withCap q').IsIntegralMatching M ∧
      (I.withCap q').IsStable M ∧
      (∀ v, |(q' v : ℤ) - (I.cap v : ℤ)| ≤ (ℓ : ℤ) - 1) ∧
      ∑ v : V, I.cap v ≤ ∑ v : V, q' v ∧
      ∑ v : V, q' v ≤ ∑ v : V, I.cap v + (ℓ - 1) := by
  classical
  -- Step 1: break ties to obtain strict preferences `pref'`.
  have href_ex : ∀ v : V, ∃ p : WeakPref E,
      p.IsStrict ∧ ∀ e₁ e₂, (I.pref v).gt e₁ e₂ → p.gt e₁ e₂ :=
    fun v => (I.pref v).exists_strict_refinement
  let pref' : V → WeakPref E := fun v => (href_ex v).choose
  have hstrict' : ∀ v, (pref' v).IsStrict := fun v => (href_ex v).choose_spec.1
  have href' : ∀ v e₁ e₂, (I.pref v).gt e₁ e₂ → (pref' v).gt e₁ e₂ :=
    fun v => (href_ex v).choose_spec.2
  let I₁ : IndexedSHM V E := I.withPref pref'
  -- Step 2: add Claim 1 dummy singleton edges to `I₁`.
  let I₂ := I₁.addDummyEdges
  have hsize₂ : ∀ e, (I₂.verts e).card ≤ ℓ := by
    rintro (e | ⟨w, j⟩)
    · exact hsize e
    · simpa [I₂, addDummyEdges] using hℓ
  have hstrict₂ : ∀ v e₁ e₂, v ∈ I₂.verts e₁ → v ∈ I₂.verts e₂ →
      (I₂.pref v).ge e₁ e₂ → (I₂.pref v).ge e₂ e₁ → e₁ = e₂ := by
    intro v e₁ e₂ hv₁ hv₂ h12 h21
    simp only [I₂, addDummyEdges, addDummyPref, I₁, withPref] at h12 h21
    cases e₁ with
    | inl a =>
      cases e₂ with
      | inl b => exact congrArg Sum.inl ((WeakPref.isStrict_iff _).1 (hstrict' v) a b h12 h21)
      | inr d => exact False.elim h21
    | inr d₁ =>
      cases e₂ with
      | inl b => exact False.elim h12
      | inr d₂ =>
        rcases d₁ with ⟨w₁, j₁⟩
        rcases d₂ with ⟨w₂, j₂⟩
        have hw₁ : v = w₁ := Finset.mem_singleton.1 hv₁
        have hw₂ : v = w₂ := Finset.mem_singleton.1 hv₂
        subst hw₁
        have hweq : w₂ = v := hw₂.symm
        subst hweq
        have hj : j₁ = j₂ := Fin.ext (le_antisymm h12 h21)
        rw [hj]
  -- Step 3: apply Scarf's Lemma to `I₂` to get a dominating extreme point `x*`.
  obtain ⟨xstar, hxExt, hxDom⟩ := I₂.exists_scarf_dominating_extremePoint hstrict₂
  have hxFr : I₂.IsFractionalMatching xstar :=
    (I₂.mem_nonnegPolyhedron_scarf_iff xstar).1 hxExt.1
  have hxStab : I₂.IsStable xstar := (I₂.isStable_iff_isScarfDominating hxFr).2 hxDom
  have hxSat : ∀ v, I₂.vertexLoad xstar v = I₂.cap v :=
    I₁.addDummyEdges_all_saturated hxFr hxStab
  have hxAgg : ∑ e, xstar e * (I₂.verts e).card = ∑ v : V, (I₂.cap v : ℝ) := by
    rw [← I₂.sum_vertexLoad_eq_sum_card xstar]
    exact Finset.sum_congr rfl fun v _ => hxSat v
  -- `xstar` is an extreme point of `I₂.shmPolytope Finset.univ true xstar` (a subset of Scarf's
  -- polyhedron containing `xstar`).
  have hxPolyExt : xstar ∈ (I₂.shmPolytope Finset.univ true xstar).extremePoints ℝ := by
    refine ⟨⟨fun e => (hxFr.1 e).1, fun e => (hxFr.1 e).2, fun v _ => hxSat v, fun _ => hxAgg,
      fun _ h => h, fun _ h => h⟩, fun a ha b hb hseg => ?_⟩
    have hsub : I₂.shmPolytope Finset.univ true xstar ⊆
        nonnegPolyhedron I₂.scarfMatrix I₂.scarfRHS := fun y hy =>
      (I₂.mem_nonnegPolyhedron_scarf_iff y).2
        ⟨fun e => ⟨hy.1 e, hy.2.1 e⟩, fun v => (hy.2.2.1 v (Finset.mem_univ v)).le⟩
    exact hxExt.2 (hsub ha) (hsub hb) hseg
  -- Step 4: run Algorithm 1 iterative rounding loop from `⟨Finset.univ, true, xstar⟩`.
  obtain ⟨sEnd, _steps, _hsteps, _htr, hz01, hzx0, hzx1, hzv, hza1, hza2⟩ :=
    I₂.shm_iterative_rounding_loop ℓ hℓ hsize₂ xstar (Fintype.card V + 1)
      ⟨Finset.univ, true, xstar⟩ (by simp) hxPolyExt (fun _ h => h) (fun _ h => h)
      hxAgg.ge (fun v hv => absurd (Finset.mem_univ v) hv)
      (fun h => Bool.false_ne_true h.symm |>.elim)
  -- Step 5: apply Lemma 1 (`rounding_stable`) on `I₂`.
  let q' : V → ℕ := I₂.roundedCap xstar sEnd.vec
  have hlem1 := I₂.rounding_stable hxExt.1 hxDom hz01 hzx0 hzx1
  have hq'_eq (v : V) : (q' v : ℝ) = I₂.vertexLoad sEnd.vec v := by
    dsimp only [q', roundedCap]
    rw [ite_eq_left_iff.2 (fun h => absurd (hxSat v) h), I₂.vertexLoad_eq_card_of_zero_one hz01 v]
  -- Step 6: restrict back to `I₁` via Claim 1 and lift stability to `I` via tie-breaking.
  have hres := I₁.isStable_restrict_of_addDummyEdges q' hlem1.1.1 hlem1.2
  let M : E → ℝ := fun e => sEnd.vec (Sum.inl e)
  have hMint : (I.withCap q').IsIntegralMatching M :=
    ⟨hres.1, fun e => hz01 (Sum.inl e)⟩
  have hMstab : (I.withCap q').IsStable M :=
    (I.withCap q').isStable_of_refinement pref' href' hres.2
  refine ⟨q', M, hMint, hMstab, fun v => ?_, ?_, ?_⟩
  · have hv := hzv v
    rw [← hq'_eq v] at hv
    have hv' : |((q' v : ℤ) - (I.cap v : ℤ) : ℝ)| ≤ (((ℓ : ℤ) - 1 : ℤ) : ℝ) := by
      have hcast : (((ℓ - 1 : ℕ) : ℝ)) = ((ℓ : ℤ) - 1 : ℤ) := by
        rw [Nat.cast_sub hℓ]; norm_num
      simpa [I₂, addDummyEdges, I₁, withPref, hcast] using hv
    have hv'' : (|((q' v : ℤ) - (I.cap v : ℤ))| : ℝ) ≤ (((ℓ : ℤ) - 1 : ℤ) : ℝ) := by
      simpa [Int.cast_abs] using hv'
    exact_mod_cast hv''
  · have hsum_q' : ∑ v : V, (q' v : ℝ) = ∑ e, sEnd.vec e * (I₂.verts e).card := by
      rw [← I₂.sum_vertexLoad_eq_sum_card sEnd.vec]
      exact Finset.sum_congr rfl fun v _ => hq'_eq v
    have hle : (∑ v : V, (I.cap v : ℝ)) ≤ ∑ v : V, (q' v : ℝ) := by
      rw [hsum_q']; simpa [I₂, addDummyEdges, I₁, withPref] using hza1
    exact_mod_cast hle
  · have hsum_q' : ∑ v : V, (q' v : ℝ) = ∑ e, sEnd.vec e * (I₂.verts e).card := by
      rw [← I₂.sum_vertexLoad_eq_sum_card sEnd.vec]
      exact Finset.sum_congr rfl fun v _ => hq'_eq v
    have hle : (∑ v : V, (q' v : ℝ)) ≤ (∑ v : V, (I.cap v : ℝ)) + ((ℓ - 1 : ℕ) : ℝ) := by
      rw [hsum_q']; simpa [I₂, addDummyEdges, I₁, withPref] using hza2
    have hle' : ((∑ v : V, q' v : ℕ) : ℝ) ≤ ((∑ v : V, I.cap v + (ℓ - 1) : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_sum] using hle
    exact_mod_cast hle'

end IndexedSHM

/-! ## Hypergraph Model (`SHMInstance`), Theorem 1, and Theorem 2 (Stable Fixtures) -/

/-- An instance of **Stable Hypergraph Matching (`SHM`)** (`main.tex:147, 214, 227`):
a hypergraph `(V, edges)` with nonempty hyperedges, integer vertex capacities `cap : V → ℕ`, and
weak preference orders `pref : V → WeakPref (Finset V)` (possibly with ties). -/
@[ext]
structure SHMInstance (V : Type*) where
  /-- Set of hyperedges `ℰ ⊆ 2^V \ {∅}`. -/
  edges : Finset (Finset V)
  /-- Every hyperedge is nonempty (`main.tex:147`). -/
  nonempty_edge : ∀ e ∈ edges, e.Nonempty
  /-- Integer capacities `q(v) ∈ ℤ₊` (`main.tex:214`). -/
  cap : V → ℕ
  /-- Weak preference orders `≽_v` over hyperedges (`main.tex:214`). -/
  pref : V → WeakPref (Finset V)

namespace SHMInstance

variable {V : Type*}

/-- Replace the capacity function `q` of an `SHMInstance` with `q'`. -/
@[expose]
def withCap (I : SHMInstance V) (q' : V → ℕ) : SHMInstance V where
  edges := I.edges
  nonempty_edge := I.nonempty_edge
  cap := q'
  pref := I.pref

/-- Replace the preference profile of an `SHMInstance` with `pref'`. -/
@[expose]
def withPref (I : SHMInstance V) (pref' : V → WeakPref (Finset V)) : SHMInstance V where
  edges := I.edges
  nonempty_edge := I.nonempty_edge
  cap := I.cap
  pref := pref'

/-- View an `SHMInstance V` as an `IndexedSHM` indexed by its hyperedge subtype `I.edges`. -/
def toIndexed (I : SHMInstance V) : IndexedSHM V I.edges where
  verts e := e.1
  nonempty_verts e := I.nonempty_edge e.1 e.2
  cap := I.cap
  pref v := (I.pref v).comap Subtype.val

/-- Total load `|M(v)| = ∑_{e ∈ ℰ, v ∈ e} M(e)` at vertex `v` (`main.tex:162`). -/
noncomputable def vertexLoad (I : SHMInstance V) (M : I.edges → ℝ) (v : V) : ℝ :=
  I.toIndexed.vertexLoad M v

/-- A fractional matching `M : ℰ → [0, 1]` satisfying `|M(v)| ≤ q(v)` (`main.tex:152-155`). -/
def IsFractionalMatching (I : SHMInstance V) (M : I.edges → ℝ) : Prop :=
  I.toIndexed.IsFractionalMatching M

/-- An integral matching `M : ℰ → {0, 1}` satisfying `|M(v)| ≤ q(v)` (`main.tex:156`). -/
def IsIntegralMatching (I : SHMInstance V) (M : I.edges → ℝ) : Prop :=
  I.toIndexed.IsIntegralMatching M

/-- **Definition 1 (`main.tex:216-218`)**: `f ∈ ℰ` blocks `M` if `M(f) < 1` and every `v ∈ f`
is either unsaturated or incident to an edge `e` with `M(e) > 0` and `f ≻_v e`. -/
def IsBlockedBy (I : SHMInstance V) (M : I.edges → ℝ) (f : I.edges) : Prop :=
  I.toIndexed.IsBlockedBy M f

/-- **Definition 2 (`main.tex:223-225`)**: `M` is stable if no edge blocks it. -/
def IsStable (I : SHMInstance V) (M : I.edges → ℝ) : Prop :=
  I.toIndexed.IsStable M

/-- Tie-breaking preserves stability on `SHMInstance` (`main.tex:312-316`). -/
theorem isStable_of_refinement (I : SHMInstance V) (pref' : V → WeakPref (Finset V))
    (href : ∀ v e₁ e₂, (I.pref v).gt e₁ e₂ → (pref' v).gt e₁ e₂) {M : I.edges → ℝ}
    (hstab : (I.withPref pref').IsStable M) : I.IsStable M :=
  I.toIndexed.isStable_of_refinement (fun v => (pref' v).comap Subtype.val)
    (fun v e₁ e₂ h => (WeakPref.comap_gt _ _ _ _).2 (href v e₁.1 e₂.1
      ((WeakPref.comap_gt _ _ _ _).1 h)))
    hstab

/-- **Lemma 1 (`lemma:hyp-1`, `main.tex:356-370`)** on `SHMInstance`. -/
theorem rounding_stable (I : SHMInstance V) {x y : I.edges → ℝ}
    (hx : x ∈ nonnegPolyhedron I.toIndexed.scarfMatrix I.toIndexed.scarfRHS)
    (hdom : IsScarfDominating I.toIndexed.scarfMatrix I.toIndexed.scarfRHS
      I.toIndexed.scarfPref x)
    (hy01 : ∀ e, y e = 0 ∨ y e = 1)
    (hy0 : ∀ e, x e = 0 → y e = 0) (hy1 : ∀ e, x e = 1 → y e = 1) :
    let q' := I.toIndexed.roundedCap x y
    (I.withCap q').IsIntegralMatching y ∧ (I.withCap q').IsStable y :=
  I.toIndexed.rounding_stable hx hdom hy01 hy0 hy1

end SHMInstance

/-- **Theorem 1 (`main.tex:408-458`)**:
For any instance `I` of Stable Hypergraph Matching (`SHM`) whose hyperedges have size at most `ℓ`
(`1 ≤ ℓ`, generalizing the paper's `ℓ ≥ 2`), there exist modified capacities `q' : V → ℕ` and an
integral matching `M` such that:
1. `M` is feasible and stable with respect to `q'`,
2. `|q'(v) - q(v)| ≤ ℓ - 1` for every vertex `v`, and
3. `∑ v, q(v) ≤ ∑ v, q'(v) ≤ ∑ v, q(v) + (ℓ - 1)`. -/
theorem shm_near_feasible_stable_matching {V : Type*} [Fintype V] (I : SHMInstance V)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hsize : ∀ e ∈ I.edges, e.card ≤ ℓ) :
    ∃ (q' : V → ℕ) (M : I.edges → ℝ),
      (I.withCap q').IsIntegralMatching M ∧
      (I.withCap q').IsStable M ∧
      (∀ v, |(q' v : ℤ) - (I.cap v : ℤ)| ≤ (ℓ : ℤ) - 1) ∧
      ∑ v : V, I.cap v ≤ ∑ v : V, q' v ∧
      ∑ v : V, q' v ≤ ∑ v : V, I.cap v + (ℓ - 1) :=
  I.toIndexed.algorithm1_near_feasible ℓ hℓ fun e => hsize e.1 e.2

/-- **Theorem 2 (`main.tex:464-466`, Stable Fixtures)**:
For any instance `I` of Stable Fixtures (SHM restricted to graphs, where every edge has size `2`),
there exist modified capacities `q' : V → ℕ` and an integral matching `M` such that `M` is feasible
and stable with respect to `q'`, `|q'(v) - q(v)| ≤ 1` for every vertex `v`, and
`∑ v, q(v) ≤ ∑ v, q'(v) ≤ ∑ v, q(v) + 1`. -/
theorem stableFixtures_near_feasible_stable_matching {V : Type*} [Fintype V] (I : SHMInstance V)
    (hgraph : ∀ e ∈ I.edges, e.card = 2) :
    ∃ (q' : V → ℕ) (M : I.edges → ℝ),
      (I.withCap q').IsIntegralMatching M ∧
      (I.withCap q').IsStable M ∧
      (∀ v, |(q' v : ℤ) - (I.cap v : ℤ)| ≤ 1) ∧
      ∑ v : V, I.cap v ≤ ∑ v : V, q' v ∧
      ∑ v : V, q' v ≤ ∑ v : V, I.cap v + 1 :=
  shm_near_feasible_stable_matching I 2 (by omega) fun e he => (hgraph e he).le

/-! ## Non-Vacuity Witness (`K₃` Stable Roommates / Stable Fixtures Triangle) -/

/-- Concrete intended-domain witness: the cyclic `K₃` Stable Roommates / Stable Fixtures instance
with `q ≡ 1` (`0 : {0,1} ≻ {0,2}`, `1 : {1,2} ≻ {0,1}`, `2 : {0,2} ≻ {1,2}`). Every edge has
size `2`, NO exact integral stable matching exists under `q ≡ 1`, and Theorem 2 yields a
near-feasible stable matching with `|q'(v) - 1| ≤ 1` and `3 ≤ ∑ q' ≤ 4`. -/
theorem shm_nonvacuity_triangle :
    ∃ (I : SHMInstance (Fin 3)),
      (∀ e ∈ I.edges, e.card = 2) ∧
      (∀ M : I.edges → ℝ, I.IsIntegralMatching M → ¬ I.IsStable M) ∧
      (∃ (q' : Fin 3 → ℕ) (M : I.edges → ℝ),
        (I.withCap q').IsIntegralMatching M ∧
        (I.withCap q').IsStable M ∧
        (∀ v, |(q' v : ℤ) - (I.cap v : ℤ)| ≤ 1) ∧
        ∑ v : Fin 3, I.cap v ≤ ∑ v : Fin 3, q' v ∧
        ∑ v : Fin 3, q' v ≤ ∑ v : Fin 3, I.cap v + 1) := by
  let e01 : Finset (Fin 3) := {0, 1}
  let e12 : Finset (Fin 3) := {1, 2}
  let e02 : Finset (Fin 3) := {0, 2}
  let r : Fin 3 → Finset (Fin 3) → ℕ := fun v e =>
    match v with
    | 0 => if e = e01 then 0 else if e = e02 then 1 else 2
    | 1 => if e = e12 then 0 else if e = e01 then 1 else 2
    | 2 => if e = e02 then 0 else if e = e12 then 1 else 2
  let I : SHMInstance (Fin 3) :=
    { edges := {e01, e12, e02}
      nonempty_edge := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
      cap := fun _ => 1
      pref := fun v =>
        { ge := fun a b => r v a ≤ r v b
          refl := fun _ => le_rfl
          trans := fun {_ _ _} => le_trans
          total := fun _ _ => le_total _ _ } }
  have hgraph : ∀ e ∈ I.edges, e.card = 2 := by
    intro e he
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  refine ⟨I, hgraph, ?_, stableFixtures_near_feasible_stable_matching I hgraph⟩
  intro M ⟨hfr, hint⟩ hstab
  let s01 : I.edges := ⟨e01, by simp [I]⟩
  let s12 : I.edges := ⟨e12, by simp [I]⟩
  let s02 : I.edges := ⟨e02, by simp [I]⟩
  have hsum_univ : (Finset.univ : Finset I.edges) = {s01, s12, s02} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by simpa [I] using he : e = e01 ∨ e = e12 ∨ e = e02) with rfl | rfl | rfl <;>
      simp [s01, s12, s02]
  have hload0 : I.vertexLoad M 0 = M s01 + M s02 := by
    simp only [SHMInstance.vertexLoad, SHMInstance.toIndexed, IndexedSHM.vertexLoad_eq_sum]
    rw [hsum_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h01 : (0 : Fin 3) ∈ s01.1 := by decide
    have h12 : (0 : Fin 3) ∉ s12.1 := by decide
    have h02 : (0 : Fin 3) ∈ s02.1 := by decide
    simp [h01, h12, h02]
  have hload1 : I.vertexLoad M 1 = M s01 + M s12 := by
    simp only [SHMInstance.vertexLoad, SHMInstance.toIndexed, IndexedSHM.vertexLoad_eq_sum]
    rw [hsum_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h01 : (1 : Fin 3) ∈ s01.1 := by decide
    have h12 : (1 : Fin 3) ∈ s12.1 := by decide
    have h02 : (1 : Fin 3) ∉ s02.1 := by decide
    simp [h01, h12, h02]
  have hload2 : I.vertexLoad M 2 = M s12 + M s02 := by
    simp only [SHMInstance.vertexLoad, SHMInstance.toIndexed, IndexedSHM.vertexLoad_eq_sum]
    rw [hsum_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h01 : (2 : Fin 3) ∉ s01.1 := by decide
    have h12 : (2 : Fin 3) ∈ s12.1 := by decide
    have h02 : (2 : Fin 3) ∈ s02.1 := by decide
    simp [h01, h12, h02]
  have hcap0 : M s01 + M s02 ≤ 1 := by
    have h := hfr.2 0; change I.vertexLoad M 0 ≤ ((1 : ℕ) : ℝ) at h; push_cast at h; linarith
  have hcap1 : M s01 + M s12 ≤ 1 := by
    have h := hfr.2 1; change I.vertexLoad M 1 ≤ ((1 : ℕ) : ℝ) at h; push_cast at h; linarith
  have hcap2 : M s12 + M s02 ≤ 1 := by
    have h := hfr.2 2; change I.vertexLoad M 2 ≤ ((1 : ℕ) : ℝ) at h; push_cast at h; linarith
  rcases hint s01 with h01 | h01 <;> rcases hint s12 with h12 | h12 <;>
    rcases hint s02 with h02 | h02
  · -- `M ≡ 0`: `s01` blocks (both `0` and `1` unsaturated).
    refine hstab s01 ⟨by linarith, fun v hv => Or.inl ?_⟩
    have : v = 0 ∨ v = 1 := by simpa [SHMInstance.toIndexed, s01, e01] using hv
    rcases this with rfl | rfl
    · change I.vertexLoad M 0 < ((1 : ℕ) : ℝ); push_cast; linarith
    · change I.vertexLoad M 1 < ((1 : ℕ) : ℝ); push_cast; linarith
  · -- `M = {s02}`: `s01` blocks (`0` prefers `e01 ≻ e02`, `1` unsaturated).
    refine hstab s01 ⟨by linarith, fun v hv => ?_⟩
    have : v = 0 ∨ v = 1 := by simpa [SHMInstance.toIndexed, s01, e01] using hv
    rcases this with rfl | rfl
    · refine Or.inr ⟨s02, by decide, by linarith, ?_⟩
      simp only [SHMInstance.toIndexed, WeakPref.gt_iff, WeakPref.comap_ge, I]
      decide
    · exact Or.inl (by change I.vertexLoad M 1 < ((1 : ℕ) : ℝ); push_cast; linarith)
  · -- `M = {s12}`: `s02` blocks (`0` unsaturated, `2` prefers `e02 ≻ e12`).
    refine hstab s02 ⟨by linarith, fun v hv => ?_⟩
    have : v = 0 ∨ v = 2 := by simpa [SHMInstance.toIndexed, s02, e02] using hv
    rcases this with rfl | rfl
    · exact Or.inl (by change I.vertexLoad M 0 < ((1 : ℕ) : ℝ); push_cast; linarith)
    · refine Or.inr ⟨s12, by decide, by linarith, ?_⟩
      simp only [SHMInstance.toIndexed, WeakPref.gt_iff, WeakPref.comap_ge, I]
      decide
  · linarith
  · -- `M = {s01}`: `s12` blocks (`1` prefers `e12 ≻ e01`, `2` unsaturated).
    refine hstab s12 ⟨by linarith, fun v hv => ?_⟩
    have : v = 1 ∨ v = 2 := by simpa [SHMInstance.toIndexed, s12, e12] using hv
    rcases this with rfl | rfl
    · refine Or.inr ⟨s01, by decide, by linarith, ?_⟩
      simp only [SHMInstance.toIndexed, WeakPref.gt_iff, WeakPref.comap_ge, I]
      decide
    · exact Or.inl (by change I.vertexLoad M 2 < ((1 : ℕ) : ℝ); push_cast; linarith)
  · linarith
  · linarith
  · linarith

end Papers.arxiv_2502_02503
