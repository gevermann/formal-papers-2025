module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huynh Thao Nhi, Huynh Viet Khanh,
   "Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras", arXiv:2503.19291,
   https://arxiv.org/abs/2503.19291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeavittPathAlgebra.Examples
public import Mathlib.RingTheory.SimpleRing.Basic
public import Papers.arxiv_2503_19291.Section3Main

/-!
# The Rose Graph $R_n$ Simple Leavitt Path Algebra Counterexamples

This module formalizes the $n$-petal rose graph family $L_K(R_n)$ (`TauCeti.RoseQuiver n`) from
Section 3 of *Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras*
(`arXiv:2503.19291`), together with sharpness results at $n = 1$ and concrete simple-cyclic
counterexample specializations on $R_2$, proved under standard Lean axioms:

1. **Simplicity, first-kind involution, and non-perfection for $n \ge 2$**:
   For every $n \ge 2$ and every field $K$, `LeavittPathAlgebra K (TauCeti.RoseQuiver n)` is a
   simple unital ring (`isSimpleRing_leavitt_roseQuiver`) whose standard involution is of the
   first kind (`isInvolutionFirstKind_leavitt_roseQuiver`), `TauCeti.RoseQuiver n` contains a cycle
   (`hasCycle_roseQuiver`), and $\mathbf{K}_{L_K(R_n)} \neq
   [\mathbf{K}_{L_K(R_n)}, \mathbf{K}_{L_K(R_n)}]$ (`skew_ne_lieBracket_roseQuiver`,
   `roseQuiver_simple_and_skew_ne_lieBracket`, `exists_simple_hasCycle_leavitt_skew_ne_lieBracket`).
2. **Sharpness at $n = 1$**:
   For $n = 1$, $\mathbf{K}_{L_K(R_1)} \neq [\mathbf{K}_{L_K(R_1)}, \mathbf{K}_{L_K(R_1)}]$ still
   holds, whereas `LeavittPathAlgebra K (TauCeti.RoseQuiver 1)` is neither simple
   (`not_isSimpleRing_leavitt_roseQuiver_one`) nor of the first kind
   (`not_isInvolutionFirstKind_leavitt_roseQuiver_one`).
3. **Simple-cyclic counterexample specializations on $R_2$**:
   `ckIdeal_inter_symm_ne_span_diag_roseQuiver_two`, `ckIdeal_inter_skew_ne_bot_roseQuiver_two`,
   `cohnMonomial_sum_skew_not_even_roseQuiver_two`, and
   `unconstrained_skew_notMem_lieBracket_roseQuiver_two`.

## Main declarations

* `Papers.arxiv_2503_19291.hasCycle_roseQuiver`,
  `Papers.arxiv_2503_19291.isSimpleRing_leavitt_roseQuiver`,
  `Papers.arxiv_2503_19291.isInvolutionFirstKind_leavitt_roseQuiver`,
  `Papers.arxiv_2503_19291.not_isSimpleRing_leavitt_roseQuiver_one`,
  `Papers.arxiv_2503_19291.not_isInvolutionFirstKind_leavitt_roseQuiver_one`,
  `Papers.arxiv_2503_19291.skew_ne_lieBracket_roseQuiver`,
  `Papers.arxiv_2503_19291.roseQuiver_simple_and_skew_ne_lieBracket`,
  `Papers.arxiv_2503_19291.exists_simple_hasCycle_leavitt_skew_ne_lieBracket`.
* `Papers.arxiv_2503_19291.ckIdeal_inter_symm_ne_span_diag_roseQuiver_two`,
  `Papers.arxiv_2503_19291.ckIdeal_inter_skew_ne_bot_roseQuiver_two`,
  `Papers.arxiv_2503_19291.cohnMonomial_sum_skew_not_even_roseQuiver_two`,
  `Papers.arxiv_2503_19291.unconstrained_skew_notMem_lieBracket_roseQuiver_two`.

## Source correspondence

* Section 1 (`Question 1`, first-kind involutions):
  `isInvolutionFirstKind_leavitt_roseQuiver`, `not_isInvolutionFirstKind_leavitt_roseQuiver_one`.
* `\label{label_theorem_main}` and Section 3 Example ($R_n$, rose with $n$ petals):
  `hasCycle_roseQuiver`, `isSimpleRing_leavitt_roseQuiver`,
  `not_isSimpleRing_leavitt_roseQuiver_one`, `skew_ne_lieBracket_roseQuiver`,
  `roseQuiver_simple_and_skew_ne_lieBracket`, `exists_simple_hasCycle_leavitt_skew_ne_lieBracket`.

## Formalization Notes

* Counterexample specializations on the simple cyclic Leavitt path algebra
  `LeavittPathAlgebra K (TauCeti.RoseQuiver 2)` ($L_K(R_2)$):
  `ckIdeal_inter_symm_ne_span_diag_roseQuiver_two` and
  `ckIdeal_inter_skew_ne_bot_roseQuiver_two`,
  `cohnMonomial_sum_skew_not_even_roseQuiver_two`, and
  `unconstrained_skew_notMem_lieBracket_roseQuiver_two`.
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver

universe w

section RoseQuiverExample

variable (K : Type w) [Field K]

/-- For every `n ≥ 1`, `TauCeti.RoseQuiver n` contains a directed cycle. -/
theorem hasCycle_roseQuiver {n : ℕ} [NeZero n] : HasCycle (TauCeti.RoseQuiver n) :=
  hasCycle_iff_exists_length_pos.mpr
    ⟨TauCeti.RoseQuiver.vertex, (TauCeti.RoseQuiver.petal ⟨0, NeZero.pos n⟩).toPath, by simp⟩

@[simp] theorem leavittVertex_roseQuiver_eq_one (n : ℕ) :
    leavittVertex K (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) = 1 := by
  have hmul : ∀ x : LeavittPathAlgebra K (TauCeti.RoseQuiver n),
      leavittVertex K TauCeti.RoseQuiver.vertex * x = x := by
    intro x
    obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective K (TauCeti.RoseQuiver n) x
    rw [← cohnToLeavitt_cohnVertex, ← map_mul]
    congr 1
    conv_lhs => rw [← (cohnBasis K).linearCombination_repr a]
    conv_rhs => rw [← (cohnBasis K).linearCombination_repr a]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with ⟨wt, ⟨u₁, p⟩, ⟨u₂, q⟩⟩
    cases u₁
    rw [mul_smul_comm, cohnBasis_apply, cohnMonomial_def, ← mul_assoc, cohnVertex_mul_cohnPath]
  have h1 := hmul 1
  rwa [mul_one] at h1

/-- First Cuntz--Krieger relation `e_i^* * e_j = δ_{i, j}` in
`LeavittPathAlgebra K (TauCeti.RoseQuiver n)`. -/
theorem rose_leavittGhostEdge_mul_leavittEdge {n : ℕ} (i j : Fin n) :
    leavittGhostEdge K (TauCeti.RoseQuiver.petal i) *
        leavittEdge K (TauCeti.RoseQuiver.petal j) =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [leavittGhostEdge_mul_leavittEdge_self, leavittVertex_roseQuiver_eq_one]
  · exact leavittGhostEdge_mul_leavittEdge_of_ne K _ _ fun hst ↦
      h (TauCeti.RoseQuiver.petal_injective (eq_of_heq (Sigma.mk.inj hst).2))

/-- Second Cuntz--Krieger relation `∑ i : Fin n, e_i * e_i^* = 1` in
`LeavittPathAlgebra K (TauCeti.RoseQuiver n)` for `n ≥ 1`. -/
theorem sum_rose_leavittEdge_mul_leavittGhostEdge {n : ℕ} [NeZero n] :
    ∑ i : Fin n,
        leavittEdge K (TauCeti.RoseQuiver.petal i) *
          leavittGhostEdge K (TauCeti.RoseQuiver.petal i) = 1 := by
  let _ : Fintype (Star (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n)) :=
    Fintype.ofEquiv (Fin n) (TauCeti.RoseQuiver.starEquivFin n).symm
  have h := leavittVertex_eq_sum_leavittEdge_mul_leavittGhostEdge K
    (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n)
    TauCeti.RoseQuiver.isRegularVertex_roseQuiver
  rw [leavittVertex_roseQuiver_eq_one] at h
  have hbij := Equiv.sum_comp (TauCeti.RoseQuiver.starEquivFin n).symm
    (fun s : Star (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) ↦
      leavittEdge K s.2 * leavittGhostEdge K s.2)
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.RoseQuiver.starEquivFin_symm_snd]).trans
    (hbij.trans h.symm)

/-- Nontriviality of `LeavittPathAlgebra K (TauCeti.RoseQuiver n)` for `n ≥ 1`. -/
instance instNontrivialLeavittRoseQuiver {n : ℕ} [NeZero n] :
    Nontrivial (LeavittPathAlgebra K (TauCeti.RoseQuiver n)) := by
  let e₀ := TauCeti.RoseQuiver.petal (⟨0, NeZero.pos n⟩ : Fin n)
  refine ⟨⟨leavittEdge K e₀, 0, fun h0 ↦ ?_⟩⟩
  have htr := leavittTraceMap_conj_pos K
    ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩ ⟨TauCeti.RoseQuiver.vertex, Path.nil⟩
  dsimp only at htr
  rw [leavittPath_nil, leavittGhostPath_nil, leavittVertex_roseQuiver_eq_one,
    one_mul, mul_one, leavittPath_toPath, h0, map_zero] at htr
  have hev := DFunLike.congr_fun (congrArg (fun p ↦ p.2.1) htr.symm)
    (Quotient.mk (posClPathSetoid _) ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩)
  simp at hev

/-- Head-first path in `TauCeti.RoseQuiver n` associated to a word `w : Fin d → Fin n`. -/
def roseWordPath {n : ℕ} :
    ∀ {d : ℕ}, (Fin d → Fin n) →
      Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex
  | 0, _ => Path.nil
  | _ + 1, w => (TauCeti.RoseQuiver.petal (w 0)).toPath.comp (roseWordPath (fun k ↦ w k.succ))

@[simp] theorem roseWordPath_length {n : ℕ} :
    ∀ {d : ℕ} (w : Fin d → Fin n), (roseWordPath w).length = d
  | 0, _ => rfl
  | _ + 1, w => by
    rw [roseWordPath, Path.length_comp, Path.length_toPath, roseWordPath_length]
    omega

private theorem leavittGhostPath_mul_leavittPath_self_rose {n : ℕ}
    {u v : TauCeti.RoseQuiver n} (p : Path u v) :
    leavittGhostPath K p * leavittPath K p = 1 := by
  induction p with
  | nil =>
    cases u
    rw [leavittGhostPath_nil, leavittPath_nil, leavittVertex_roseQuiver_eq_one, one_mul]
  | cons p e ih =>
    rename_i b c
    cases b; cases c
    rw [leavittGhostPath_cons, leavittPath_cons, mul_assoc,
      ← mul_assoc (leavittGhostPath K p), ih, one_mul,
      leavittGhostEdge_mul_leavittEdge_self, leavittVertex_roseQuiver_eq_one]

private theorem finset_sum_image_smul {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    [Module K M] (s : Finset α) (π : α → β) (c : α → K) (v : β → M) :
    ∑ a ∈ s, c a • v (π a) =
      ∑ b ∈ s.image π, (∑ a ∈ s.filter (fun a ↦ π a = b), c a) • v b := by
  have h1 : ∀ b ∈ s.image π,
      (∑ a ∈ s.filter (fun a ↦ π a = b), c a) • v b =
        ∑ a ∈ s.filter (fun a ↦ π a = b), c a • v (π a) := by
    intro b _
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to (fun _ ha ↦ Finset.mem_image_of_mem π ha)]

private theorem roseWordPath_ghost_mul_real {n : ℕ} :
    ∀ {d : ℕ} (w₁ w₂ : Fin d → Fin n),
      leavittGhostPath K (roseWordPath w₁) * leavittPath K (roseWordPath w₂) =
        if w₁ = w₂ then 1 else 0
  | 0, w₁, w₂ => by
    rw [Subsingleton.elim w₁ w₂, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact leavittGhostPath_mul_leavittPath_self_rose K _
  | d + 1, w₁, w₂ => by
    rw [roseWordPath, roseWordPath, leavittGhostPath_comp, leavittGhostPath_toPath,
      leavittPath_comp, leavittPath_toPath, mul_assoc,
      ← mul_assoc (leavittGhostEdge K _), rose_leavittGhostEdge_mul_leavittEdge]
    by_cases h0 : w₁ 0 = w₂ 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), one_mul, roseWordPath_ghost_mul_real]
      by_cases ht : (fun k : Fin d ↦ w₁ k.succ) = (fun k : Fin d ↦ w₂ k.succ)
      · have hw : w₁ = w₂ := by
          funext k
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
          · exact h0
          · exact congrFun ht j
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ht hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn)]
      · have hw : w₁ ≠ w₂ := fun heq ↦ ht (by rw [heq])
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht),
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hw)]
    · have hw : w₁ ≠ w₂ := fun heq ↦ h0 (congrFun heq 0)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h0), zero_mul, mul_zero,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hw)]

private theorem sum_roseWordPath_proj {n : ℕ} [NeZero n] :
    ∀ d : ℕ,
      ∑ w : Fin d → Fin n,
          leavittPath K (roseWordPath w) * leavittGhostPath K (roseWordPath w) = 1
  | 0 => by
    rw [Fintype.sum_unique, roseWordPath, leavittPath_nil, leavittGhostPath_nil,
      leavittVertex_roseQuiver_eq_one, mul_one]
  | d + 1 => by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin n))
        (fun w ↦ leavittPath K (roseWordPath w) * leavittGhostPath K (roseWordPath w)),
      Fintype.sum_prod_type]
    have hstep : ∀ (i : Fin n) (w' : Fin d → Fin n),
        roseWordPath (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin n) (i, w')) =
          (TauCeti.RoseQuiver.petal i).toPath.comp (roseWordPath w') := fun _ _ ↦ rfl
    simp_rw [hstep, leavittPath_comp, leavittGhostPath_comp, leavittPath_toPath,
      leavittGhostPath_toPath]
    have dinner : ∀ i : Fin n,
        ∑ w' : Fin d → Fin n,
          leavittEdge K (TauCeti.RoseQuiver.petal i) * leavittPath K (roseWordPath w') *
            (leavittGhostPath K (roseWordPath w') *
              leavittGhostEdge K (TauCeti.RoseQuiver.petal i)) =
          leavittEdge K (TauCeti.RoseQuiver.petal i) *
            leavittGhostEdge K (TauCeti.RoseQuiver.petal i) := fun i ↦ by
      have hassoc : ∀ w' : Fin d → Fin n,
          leavittEdge K (TauCeti.RoseQuiver.petal i) * leavittPath K (roseWordPath w') *
            (leavittGhostPath K (roseWordPath w') *
              leavittGhostEdge K (TauCeti.RoseQuiver.petal i)) =
          leavittEdge K (TauCeti.RoseQuiver.petal i) *
            (leavittPath K (roseWordPath w') * leavittGhostPath K (roseWordPath w')) *
              leavittGhostEdge K (TauCeti.RoseQuiver.petal i) := fun _ ↦ by
        simp only [mul_assoc]
      simp_rw [hassoc, ← Finset.sum_mul, ← Finset.mul_sum, sum_roseWordPath_proj d, mul_one]
    simp_rw [dinner]
    exact sum_rose_leavittEdge_mul_leavittGhostEdge K

private theorem exists_word_eq_of_rosePath {n : ℕ}
    (p : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex) :
    ∃ w : Fin p.length → Fin n, p = roseWordPath w := by
  have haux : ∀ (d : ℕ)
      (q : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex),
      q.length = d → ∃ w : Fin d → Fin n, q = roseWordPath w := by
    intro d
    induction d with
    | zero =>
      intro q hq
      rw [Path.eq_nil_of_length_zero q hq]
      exact ⟨Fin.elim0, rfl⟩
    | succ d ih =>
      intro q hq
      obtain ⟨s, hs⟩ : ∃ s, q = (TauCeti.pathFirstArrowEquiv _ _).symm s :=
        ⟨TauCeti.pathFirstArrowEquiv _ _ q, (Equiv.symm_apply_apply _ _).symm⟩
      rcases s with ⟨⟨_⟩⟩ | ⟨c, e, q'⟩
      · rw [hs, TauCeti.pathFirstArrowEquiv_symm_inl] at hq
        simp at hq
      · cases c
        rw [hs, TauCeti.pathFirstArrowEquiv_symm_inr] at hq ⊢
        rw [Path.length_comp, Path.length_toPath] at hq
        obtain ⟨w', hw'⟩ := ih q' (by omega)
        refine ⟨Fin.cons e w', ?_⟩
        rw [hw', roseWordPath, TauCeti.RoseQuiver.petal_def]
        rfl
  exact haux p.length p rfl

private theorem roseWordPath_comp_const {n : ℕ} (i₀ : Fin n) :
    ∀ {k m d : ℕ}, k + m = d →
      (roseWordPath (fun _ : Fin k ↦ i₀)).comp (roseWordPath (fun _ : Fin m ↦ i₀)) =
        roseWordPath (fun _ : Fin d ↦ i₀)
  | 0, m, d, h => by
    have hmd : m = d := by omega
    subst hmd
    simp [roseWordPath]
  | k + 1, m, d, h => by
    rcases d with _ | d'
    · omega
    · rw [roseWordPath, Path.comp_assoc, roseWordPath_comp_const i₀ (d := d') (by omega)]
      rfl

private theorem leavittGhostPath_mul_leavittPath_of_le_length_rose {n : ℕ}
    (q u : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex)
    (hlen : q.length ≤ u.length) :
    leavittGhostPath K q * leavittPath K u = 0 ∨
      ∃ r : Path TauCeti.RoseQuiver.vertex TauCeti.RoseQuiver.vertex,
        u = q.comp r ∧ leavittGhostPath K q * leavittPath K u = leavittPath K r := by
  rcases totalPathTo_trichotomy ⟨TauCeti.RoseQuiver.vertex, q⟩
      ⟨TauCeti.RoseQuiver.vertex, u⟩ with heq | ⟨_, y, hy, hq⟩ | ⟨_, r, _, hu⟩ | ⟨h₁, h₂⟩
  · obtain ⟨-, hqu⟩ := Sigma.mk.inj heq
    obtain rfl := eq_of_heq hqu
    refine Or.inr ⟨Path.nil, (Path.comp_nil q).symm, ?_⟩
    rw [leavittGhostPath_mul_leavittPath_self_rose, leavittPath_nil,
      leavittVertex_roseQuiver_eq_one]
  · dsimp only at hq
    have hl := congrArg Path.length hq
    rw [Path.length_comp] at hl; omega
  · dsimp only at hu
    refine Or.inr ⟨r, hu, ?_⟩
    rw [hu, leavittPath_comp, ← mul_assoc, leavittGhostPath_mul_leavittPath_self_rose, one_mul]
  · refine Or.inl ?_
    rw [← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnPath, ← map_mul,
      cohnGhostPath_mul_cohnPath_incomparable K q u h₁ h₂, map_zero]

private theorem exists_realPoly_mem_of_ne_zero_mem_rose {n : ℕ} [NeZero n]
    (I : TwoSidedIdeal (LeavittPathAlgebra K (TauCeti.RoseQuiver n)))
    {z : LeavittPathAlgebra K (TauCeti.RoseQuiver n)} (hzI : z ∈ I) (hzne : z ≠ 0) :
    ∃ (T : Finset (Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n)
        TauCeti.RoseQuiver.vertex))
      (coeff : Path TauCeti.RoseQuiver.vertex TauCeti.RoseQuiver.vertex → K),
      (∀ p ∈ T, coeff p ≠ 0) ∧ T.Nonempty ∧
      (∑ p ∈ T, coeff p • leavittPath K p) ∈ I := by
  classical
  obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective K (TauCeti.RoseQuiver n) z
  obtain ⟨S, hS_eq⟩ : ∃ S, ((cohnBasis K).repr a).support = S := ⟨_, rfl⟩
  have hz_sum : cohnToLeavitt K (TauCeti.RoseQuiver n) a =
      ∑ m ∈ S, ((cohnBasis K).repr a m) •
        (leavittPath K m.2.1.2 * leavittGhostPath K m.2.2.2) := by
    conv_lhs => rw [← (cohnBasis K).linearCombination_repr a]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hS_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, cohnBasis_apply, cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath,
      cohnToLeavitt_cohnGhostPath]
  obtain ⟨M, hM_eq⟩ : ∃ M, S.sup (fun m ↦ m.2.2.2.length) = M := ⟨_, rfl⟩
  have hex_w : ∃ w₀ : Fin M → Fin n,
      cohnToLeavitt K (TauCeti.RoseQuiver n) a * leavittPath K (roseWordPath w₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hzne
    calc cohnToLeavitt K (TauCeti.RoseQuiver n) a
        = cohnToLeavitt K (TauCeti.RoseQuiver n) a * 1 := (mul_one _).symm
      _ = cohnToLeavitt K (TauCeti.RoseQuiver n) a *
            ∑ w : Fin M → Fin n,
              leavittPath K (roseWordPath w) * leavittGhostPath K (roseWordPath w) := by
          rw [sum_roseWordPath_proj K M]
      _ = ∑ w : Fin M → Fin n,
            (cohnToLeavitt K (TauCeti.RoseQuiver n) a * leavittPath K (roseWordPath w)) *
              leavittGhostPath K (roseWordPath w) := by
          rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun w _ ↦ by rw [hall w, zero_mul]
  obtain ⟨w₀, hw₀_ne⟩ := hex_w
  obtain ⟨y, hy_def⟩ : ∃ y,
      cohnToLeavitt K (TauCeti.RoseQuiver n) a * leavittPath K (roseWordPath w₀) = y := ⟨_, rfl⟩
  rw [hy_def] at hw₀_ne
  have hyI : y ∈ I := hy_def ▸ I.mul_mem_right _ _ hzI
  have hterm : ∀ m ∈ S, ∃ r : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n)
      TauCeti.RoseQuiver.vertex, ∃ c : K,
      ((cohnBasis K).repr a m) •
        (leavittPath K m.2.1.2 * leavittGhostPath K m.2.2.2) *
          leavittPath K (roseWordPath w₀) = c • leavittPath K r := by
    intro m hm
    rcases m with ⟨w_t, ⟨u₁, pm⟩, ⟨u₂, qm⟩⟩
    cases w_t; cases u₁; cases u₂
    have hqm_le : qm.length ≤ (roseWordPath w₀).length := by
      rw [roseWordPath_length, ← hM_eq]
      exact Finset.le_sup (f := fun m : GhostMonomialIndex _ ↦ m.2.2.2.length) hm
    rcases leavittGhostPath_mul_leavittPath_of_le_length_rose K qm (roseWordPath w₀) hqm_le with
      h0 | ⟨r, -, hr⟩
    · refine ⟨Path.nil, 0, ?_⟩
      rw [smul_mul_assoc, mul_assoc, h0, mul_zero, smul_zero, zero_smul]
    · refine ⟨pm.comp r, (cohnBasis K).repr a ⟨_, ⟨_, pm⟩, ⟨_, qm⟩⟩, ?_⟩
      rw [smul_mul_assoc, mul_assoc, hr, ← leavittPath_comp]
  choose rFn cFn hrc using hterm
  have hy_sum : y = ∑ m ∈ S.attach, cFn m.1 m.2 • leavittPath K (rFn m.1 m.2) := by
    rw [← hy_def, hz_sum, Finset.sum_mul, ← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun m _ ↦ hrc m.1 m.2
  rw [finset_sum_image_smul K S.attach (fun m ↦ rFn m.1 m.2) (fun m ↦ cFn m.1 m.2)
    (leavittPath K)] at hy_sum
  let coeff : Path TauCeti.RoseQuiver.vertex TauCeti.RoseQuiver.vertex → K := fun p ↦
    ∑ m ∈ S.attach.filter (fun m ↦ rFn m.1 m.2 = p), cFn m.1 m.2
  let T := (S.attach.image (fun m ↦ rFn m.1 m.2)).filter (fun p ↦ coeff p ≠ 0)
  have hy_T : y = ∑ p ∈ T, coeff p • leavittPath K p := by
    rw [hy_sum, ← Finset.sum_filter_of_ne (p := fun p ↦ coeff p ≠ 0)]
    intro p _ hp_ne
    exact fun hc0 ↦ hp_ne (by change coeff p • leavittPath K p = 0; rw [hc0, zero_smul])
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hy_T
    exact hw₀_ne hy_T
  exact ⟨T, coeff, fun p hp ↦ (Finset.mem_filter.mp hp).2, hT_ne, hy_T ▸ hyI⟩

private theorem rose_kill_pos_conjugation {n : ℕ} (hn : 2 ≤ n) (D : ℕ)
    {r : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex}
    (hr_min : 1 ≤ r.length) (hr_max : r.length ≤ D) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let u := (roseWordPath (fun _ : Fin D ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath
    leavittGhostPath K u * leavittPath K r * leavittPath K u = 0 := by
  have _ : NeZero n := ⟨by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  change leavittGhostPath K
      ((roseWordPath (fun _ : Fin D ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath) *
    leavittPath K r *
    leavittPath K
      ((roseWordPath (fun _ : Fin D ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath) = 0
  obtain ⟨w_r, hw_r⟩ := exists_word_eq_of_rosePath r
  obtain ⟨k, hk_len⟩ : ∃ k, r.length = k := ⟨_, rfl⟩
  have hu_split : roseWordPath (fun _ : Fin D ↦ i₀) =
      (roseWordPath (fun _ : Fin k ↦ i₀)).comp (roseWordPath (fun _ : Fin (D - k) ↦ i₀)) :=
    (roseWordPath_comp_const i₀ (by omega)).symm
  let w_k : Fin k → Fin n := w_r ∘ Fin.cast hk_len.symm
  have hr_eq : r = roseWordPath w_k := by
    subst hk_len; exact hw_r
  rw [hr_eq, hu_split, leavittGhostPath_comp, leavittGhostPath_comp]
  have hmid :
      leavittGhostPath K (roseWordPath (fun _ : Fin k ↦ i₀)) * leavittPath K (roseWordPath w_k) =
        if (fun _ : Fin k ↦ i₀) = w_k then 1 else 0 :=
    roseWordPath_ghost_mul_real K _ w_k
  rw [mul_assoc (leavittGhostPath K (TauCeti.RoseQuiver.petal i₁).toPath),
    mul_assoc _ (leavittGhostPath K (roseWordPath (fun _ : Fin k ↦ i₀))), hmid]
  by_cases hw_eq : (fun _ : Fin k ↦ i₀) = w_k
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hw_eq hn), mul_one, mul_assoc]
    have hcomm_i₀ :
        (roseWordPath (fun _ : Fin k ↦ i₀)).comp (roseWordPath (fun _ : Fin (D - k) ↦ i₀)) =
          (roseWordPath (fun _ : Fin (D - k) ↦ i₀)).comp
            (roseWordPath (fun _ : Fin k ↦ i₀)) := by
      rw [roseWordPath_comp_const i₀ (d := D) (by omega),
        roseWordPath_comp_const i₀ (d := D) (by omega)]
    rw [hcomm_i₀, leavittPath_comp, leavittPath_comp,
      ← mul_assoc (leavittGhostPath K (roseWordPath (fun _ : Fin (D - k) ↦ i₀))),
      ← mul_assoc (leavittGhostPath K (roseWordPath (fun _ : Fin (D - k) ↦ i₀))),
      leavittGhostPath_mul_leavittPath_self_rose, one_mul]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [roseWordPath, leavittGhostPath_toPath, leavittPath_comp, leavittPath_toPath,
      ← mul_assoc, ← mul_assoc, rose_leavittGhostEdge_mul_leavittEdge,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hi₀₁), zero_mul, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hw_eq), mul_zero, mul_zero, zero_mul]

/-- **Simplicity of `LeavittPathAlgebra K (TauCeti.RoseQuiver n)` for `2 ≤ n`**:
over any field `K` and for every `n ≥ 2`, the Leavitt algebra $L_K(R_n)$ is a simple ring. -/
theorem isSimpleRing_leavitt_roseQuiver {n : ℕ} (hn : 2 ≤ n) :
    IsSimpleRing (LeavittPathAlgebra K (TauCeti.RoseQuiver n)) := by
  have _ : NeZero n := ⟨by omega⟩
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨z, hzI, hzne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨T, coeff, hcoeff_ne, hT_ne, hyI⟩ :=
    exists_realPoly_mem_of_ne_zero_mem_rose K I hzI hzne
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := Finset.exists_min_image T Path.length hT_ne
  have hy'I : leavittGhostPath K p_min * (∑ p ∈ T, coeff p • leavittPath K p) ∈ I :=
    I.mul_mem_left _ _ hyI
  obtain ⟨T_rest, hT_rest⟩ : ∃ T_rest, T.erase p_min = T_rest := ⟨_, rfl⟩
  have hy'_init : leavittGhostPath K p_min * (∑ p ∈ T, coeff p • leavittPath K p) =
      coeff p_min • 1 +
        ∑ p ∈ T_rest, coeff p • (leavittGhostPath K p_min * leavittPath K p) := by
    rw [← Finset.add_sum_erase T _ hp_min_mem, hT_rest, mul_add, mul_smul_comm,
      leavittGhostPath_mul_leavittPath_self_rose, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ mul_smul_comm _ _ _
  have hrest_term : ∀ p ∈ T_rest,
      ∃ r : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex,
      ∃ c : K, 1 ≤ r.length ∧
        coeff p • (leavittGhostPath K p_min * leavittPath K p) = c • leavittPath K r := by
    intro p hp
    rw [← hT_rest] at hp
    obtain ⟨hp_ne, hpT⟩ := Finset.mem_erase.mp hp
    have hlen := hp_min_le p hpT
    let e₀ := (TauCeti.RoseQuiver.petal (⟨0, by omega⟩ : Fin n)).toPath
    rcases leavittGhostPath_mul_leavittPath_of_le_length_rose K p_min p hlen with
      h0 | ⟨r, hpr, hr⟩
    · refine ⟨e₀, 0, ?_, ?_⟩
      · rw [Path.length_toPath]
      · rw [h0, smul_zero, zero_smul]
    · have hr_pos : 1 ≤ r.length := by
        by_contra hr0
        have hr_nil : r = Path.nil := Path.eq_nil_of_length_zero r (by omega)
        rw [hr_nil, Path.comp_nil] at hpr
        exact hp_ne hpr
      exact ⟨r, coeff p, hr_pos, by rw [hr]⟩
  choose rRest cRest hrRest using hrest_term
  have hrest_sum :
      ∑ p ∈ T_rest, coeff p • (leavittGhostPath K p_min * leavittPath K p) =
        ∑ r ∈ T_rest.attach.image (fun p ↦ rRest p.1 p.2),
          (∑ p ∈ T_rest.attach.filter (fun p ↦ rRest p.1 p.2 = r), cRest p.1 p.2) •
            leavittPath K r := by
    rw [← Finset.sum_attach T_rest]
    have h1 : ∑ p ∈ T_rest.attach,
          coeff p.1 • (leavittGhostPath K p_min * leavittPath K p.1) =
        ∑ p ∈ T_rest.attach, cRest p.1 p.2 • leavittPath K (rRest p.1 p.2) :=
      Finset.sum_congr rfl fun p _ ↦ (hrRest p.1 p.2).2
    rw [h1]
    exact finset_sum_image_smul K T_rest.attach (fun p ↦ rRest p.1 p.2)
      (fun p ↦ cRest p.1 p.2) (leavittPath K)
  obtain ⟨U, hU_def⟩ : ∃ U, T_rest.attach.image (fun p ↦ rRest p.1 p.2) = U := ⟨_, rfl⟩
  let bFn : Path TauCeti.RoseQuiver.vertex TauCeti.RoseQuiver.vertex → K :=
    fun r ↦ ∑ p ∈ T_rest.attach.filter (fun p ↦ rRest p.1 p.2 = r), cRest p.1 p.2
  have hU_pos : ∀ r ∈ U, 1 ≤ r.length := by
    intro r hr
    rw [← hU_def] at hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
    exact (hrRest p.1 p.2).1
  have hy'I_eq : coeff p_min • 1 + ∑ r ∈ U, bFn r • leavittPath K r ∈ I := by
    rw [hy'_init, hrest_sum, hU_def] at hy'I
    exact hy'I
  obtain ⟨D, hD_eq⟩ : ∃ D, U.sup Path.length = D := ⟨_, rfl⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let u := (roseWordPath (fun _ : Fin D ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath
  have hu_conj :
      leavittGhostPath K u * (coeff p_min • 1 + ∑ r ∈ U, bFn r • leavittPath K r) *
        leavittPath K u = coeff p_min • 1 := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      leavittGhostPath_mul_leavittPath_self_rose, Finset.mul_sum, Finset.sum_mul]
    have hsum0 : ∑ r ∈ U,
        leavittGhostPath K u * (bFn r • leavittPath K r) * leavittPath K u = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrmax : r.length ≤ D := hD_eq ▸ Finset.le_sup hr
      rw [mul_smul_comm, smul_mul_assoc,
        rose_kill_pos_conjugation K hn D (hU_pos r hr) hrmax, smul_zero]
    rw [hsum0, add_zero]
  have hc_mem : coeff p_min • (1 : LeavittPathAlgebra K (TauCeti.RoseQuiver n)) ∈ I :=
    hu_conj ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hy'I_eq)
  have hone : ((coeff p_min)⁻¹ • (1 : LeavittPathAlgebra K (TauCeti.RoseQuiver n))) *
      (coeff p_min • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (hcoeff_ne p_min hp_min_mem), one_smul]
  exact hone ▸ I.mul_mem_left _ _ hc_mem

/-- For `n = 1`, `LeavittPathAlgebra K (TauCeti.RoseQuiver 1)` is *not* simple (sharpness of the
`2 ≤ n` hypothesis on the rose graph). -/
theorem not_isSimpleRing_leavitt_roseQuiver_one :
    ¬ IsSimpleRing (LeavittPathAlgebra K (TauCeti.RoseQuiver 1)) := by
  intro hS
  let augAlg : LeavittPathAlgebra K (TauCeti.RoseQuiver 1) →ₙₐ[K] K :=
    LeavittPathAlgebra.liftNonUnitalAlgHom K
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ mul_one 1)
      (fun {u v} h ↦ absurd (Subsingleton.elim u v) h)
      (fun _ ↦ one_mul 1) (fun _ ↦ mul_one 1)
      (fun _ ↦ one_mul 1) (fun _ ↦ mul_one 1)
      (fun _ ↦ mul_one 1)
      (fun {u v v'} e f hef ↦ by
        cases u; cases v; cases v'
        have hef_eq : e = f := Fin.ext (by omega)
        exact absurd (congrArg (Sigma.mk _) hef_eq) hef)
      (fun u _ _ ↦ by
        cases u
        have hbij := Equiv.sum_comp (TauCeti.RoseQuiver.starEquivFin 1).symm
          (fun _ : Star (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver 1) ↦ (1 : K) * 1)
        rw [← hbij, Fintype.sum_unique, mul_one])
  let aug : LeavittPathAlgebra K (TauCeti.RoseQuiver 1) →ₙ+* K :=
    { toFun := augAlg
      map_zero' := map_zero augAlg
      map_add' := map_add augAlg
      map_mul' := map_mul augAlg }
  let J := TwoSidedIdeal.ker aug
  let e₀ := TauCeti.RoseQuiver.petal (0 : Fin 1)
  have haug_v : aug 1 = 1 := by
    rw [← leavittVertex_roseQuiver_eq_one K 1]
    change TwoSidedIdeal.Quotient.lift _ _ _
      (TwoSidedIdeal.Quotient.mk _ (DoubledPathAlgebra.vertex K _)) = 1
    rw [TwoSidedIdeal.Quotient.lift_mk]
    exact DoubledPathAlgebra.liftNonUnitalAlgHom_vertex K
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ mul_one 1)
      (fun {u v} h ↦ absurd (Subsingleton.elim u v) h)
      (fun _ ↦ mul_one 1) (fun _ ↦ mul_one 1) _
  have haug_e : aug (leavittEdge K e₀) = 1 := by
    change TwoSidedIdeal.Quotient.lift _ _ _
      (TwoSidedIdeal.Quotient.mk _ (DoubledPathAlgebra.edge K e₀)) = 1
    rw [TwoSidedIdeal.Quotient.lift_mk]
    exact DoubledPathAlgebra.liftNonUnitalAlgHom_edge K
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ mul_one 1)
      (fun {u v} h ↦ absurd (Subsingleton.elim u v) h)
      (fun _ ↦ mul_one 1) (fun _ ↦ mul_one 1) (fun _ ↦ one_mul 1) e₀
  have hmemJ : leavittEdge K e₀ - 1 ∈ J := by
    rw [TwoSidedIdeal.mem_ker, map_sub, haug_e, haug_v, sub_self]
  have hne_zero : leavittEdge K e₀ - 1 ≠ 0 := by
    intro hsub
    have he1 : leavittEdge K e₀ = 1 := sub_eq_zero.mp hsub
    have htr_e := leavittTraceMap_conj_pos K
      ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩ ⟨TauCeti.RoseQuiver.vertex, Path.nil⟩
    dsimp only at htr_e
    rw [leavittPath_nil, leavittGhostPath_nil, leavittVertex_roseQuiver_eq_one,
      one_mul, mul_one, leavittPath_toPath, he1, ← leavittVertex_roseQuiver_eq_one K 1] at htr_e
    have hmon : cohnToLeavitt K (TauCeti.RoseQuiver 1)
        (cohnMonomial K ⟨TauCeti.RoseQuiver.vertex, ⟨TauCeti.RoseQuiver.vertex, Path.nil⟩,
          ⟨TauCeti.RoseQuiver.vertex, Path.nil⟩⟩) =
        leavittVertex K TauCeti.RoseQuiver.vertex := by
      rw [cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath,
        leavittPath_nil, leavittGhostPath_nil, leavittVertex_mul_self]
    rw [← hmon, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial, monomialTraceRaw_diag,
      rawToTraceCodomain_apply] at htr_e
    have hev := DFunLike.congr_fun (congrArg (fun p ↦ p.2.1) htr_e.symm)
      (Quotient.mk (posClPathSetoid _) ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩)
    simp at hev
  rcases eq_bot_or_eq_top J with hJ_bot | hJ_top
  · rw [hJ_bot] at hmemJ; exact hne_zero hmemJ
  · have h1J : (1 : LeavittPathAlgebra K (TauCeti.RoseQuiver 1)) ∈ J :=
      hJ_top.symm ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, haug_v] at h1J
    exact one_ne_zero h1J

private theorem rose_vPath_ghost_mul_real {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let va := (roseWordPath (fun _ : Fin a ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath
    let vb := (roseWordPath (fun _ : Fin b ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath
    leavittGhostPath K va * leavittPath K vb = if a = b then 1 else 0 := by
  have _ : NeZero n := ⟨by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hlt : ∀ {c d : ℕ}, c < d →
      leavittGhostPath K
          ((roseWordPath (fun _ : Fin c ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath) *
        leavittPath K
          ((roseWordPath (fun _ : Fin d ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath) = 0 := by
    intro c d hcd
    obtain ⟨k, rfl⟩ : ∃ k, d = c + (k + 1) := ⟨d - c - 1, by omega⟩
    rw [(roseWordPath_comp_const i₀ (k := c) (m := k + 1) (d := c + (k + 1)) rfl).symm,
      roseWordPath, leavittGhostPath_comp, leavittGhostPath_toPath,
      leavittPath_comp, leavittPath_comp, leavittPath_comp, leavittPath_toPath]
    simp only [mul_assoc]
    rw [← mul_assoc (leavittGhostPath K (roseWordPath (fun _ : Fin c ↦ i₀))),
      leavittGhostPath_mul_leavittPath_self_rose, one_mul,
      ← mul_assoc (leavittGhostEdge K (TauCeti.RoseQuiver.petal i₁)),
      rose_leavittGhostEdge_mul_leavittEdge,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hi₀₁), zero_mul]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_right_iff.mpr (by omega)]
    exact hlt hab
  · rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd rfl hn')]
    exact leavittGhostPath_mul_leavittPath_self_rose K _
  · rw [ite_eq_right_iff.mpr (by omega)]
    apply star_injective
    rw [star_mul, star_leavittPath, star_leavittGhostPath, star_zero]
    exact hlt hba

private theorem rose_ghostPath_mul_vPath {n : ℕ} (hn : 2 ≤ n) {M : ℕ}
    (q : Path (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver n) TauCeti.RoseQuiver.vertex)
    (hq : q.length ≤ M) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let u := (roseWordPath (fun _ : Fin M ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath
    leavittGhostPath K q * leavittPath K u = 0 ∨
      ∃ d : ℕ, leavittGhostPath K q * leavittPath K u =
        leavittPath K
          ((roseWordPath (fun _ : Fin d ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨w_q, hw_q⟩ := exists_word_eq_of_rosePath q
  obtain ⟨k, hk⟩ : ∃ k, q.length = k := ⟨_, rfl⟩
  let w_k : Fin k → Fin n := w_q ∘ Fin.cast hk.symm
  have hq_eq : q = roseWordPath w_k := by subst hk; exact hw_q
  have hsplit : roseWordPath (fun _ : Fin M ↦ i₀) =
      (roseWordPath (fun _ : Fin k ↦ i₀)).comp (roseWordPath (fun _ : Fin (M - k) ↦ i₀)) :=
    (roseWordPath_comp_const i₀ (by omega)).symm
  change leavittGhostPath K q *
    leavittPath K ((roseWordPath (fun _ : Fin M ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath) =
      0 ∨ _
  rw [hq_eq, hsplit, Path.comp_assoc, leavittPath_comp, ← mul_assoc,
    roseWordPath_ghost_mul_real K w_k (fun _ : Fin k ↦ i₀)]
  by_cases hw : w_k = fun _ : Fin k ↦ i₀
  · right
    refine ⟨M - k, ?_⟩
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hw hn'), one_mul]
  · left
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hw), zero_mul]

/-- For every `n ≥ 2`, the standard involution on `LeavittPathAlgebra K (TauCeti.RoseQuiver n)` is
of the first kind (`Z(L_K(R_n)) = K · 1`). -/
theorem isInvolutionFirstKind_leavitt_roseQuiver {n : ℕ} (hn : 2 ≤ n) :
    IsInvolutionFirstKind K (LeavittPathAlgebra K (TauCeti.RoseQuiver n)) := by
  have _ : NeZero n := ⟨by omega⟩
  classical
  refine ⟨inferInstance, fun z hz ↦ ?_⟩
  obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective K (TauCeti.RoseQuiver n) z
  let S := ((cohnBasis K).repr a).support
  have hz_sum : cohnToLeavitt K (TauCeti.RoseQuiver n) a =
      ∑ m ∈ S, ((cohnBasis K).repr a m) •
        (leavittPath K m.2.1.2 * leavittGhostPath K m.2.2.2) := by
    conv_lhs => rw [← (cohnBasis K).linearCombination_repr a]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, cohnBasis_apply, cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath,
      cohnToLeavitt_cohnGhostPath]
  let M := S.sup (fun m : GhostMonomialIndex _ ↦ max m.2.1.2.length m.2.2.2.length)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let u := (roseWordPath (fun _ : Fin M ↦ i₀)).comp (TauCeti.RoseQuiver.petal i₁).toPath
  have hz_conj :
      cohnToLeavitt K (TauCeti.RoseQuiver n) a =
        leavittGhostPath K u * cohnToLeavitt K (TauCeti.RoseQuiver n) a * leavittPath K u := by
    rw [mul_assoc, hz (leavittPath K u), ← mul_assoc,
      leavittGhostPath_mul_leavittPath_self_rose, one_mul]
  rw [hz_conj]
  conv_lhs => rw [hz_sum]
  conv_rhs => rw [hz_sum]
  rw [Finset.mul_sum, Finset.sum_mul, star_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rcases m with ⟨wt, ⟨u₁, pm⟩, ⟨u₂, qm⟩⟩
  cases wt; cases u₁; cases u₂
  have hle_max : max pm.length qm.length ≤ M :=
    Finset.le_sup (f := fun m : GhostMonomialIndex _ ↦ max m.2.1.2.length m.2.2.2.length) hm
  have hpm : pm.length ≤ M := (le_max_left _ _).trans hle_max
  have hqm : qm.length ≤ M := (le_max_right _ _).trans hle_max
  rw [mul_smul_comm, smul_mul_assoc, LeavittPathAlgebra.star_smul_ring]
  congr 1
  have hassoc : leavittGhostPath K u * (leavittPath K pm * leavittGhostPath K qm) *
      leavittPath K u =
      star (leavittGhostPath K pm * leavittPath K u) *
        (leavittGhostPath K qm * leavittPath K u) := by
    simp only [star_mul, star_leavittPath, star_leavittGhostPath, mul_assoc]
  rw [hassoc]
  rcases rose_ghostPath_mul_vPath K hn pm hpm with hp0 | ⟨d₁, hpd⟩
  · rw [hp0, star_zero, zero_mul, star_zero]
  · rcases rose_ghostPath_mul_vPath K hn qm hqm with hq0 | ⟨d₂, hqd⟩
    · rw [hq0, mul_zero, star_zero]
    · rw [hpd, star_leavittPath, hqd, rose_vPath_ghost_mul_real K hn d₁ d₂]
      split_ifs <;> simp

/-- For `n = 1`, the standard involution on `LeavittPathAlgebra K (TauCeti.RoseQuiver 1)` is *not*
of the first kind (the loop generator `e₀` is central in $L_K(R_1) \cong K[t, t^{-1}]$, yet
`star e₀ = e₀^* ≠ e₀`). -/
theorem not_isInvolutionFirstKind_leavitt_roseQuiver_one :
    ¬ IsInvolutionFirstKind K (LeavittPathAlgebra K (TauCeti.RoseQuiver 1)) := by
  rintro ⟨-, hcent⟩
  let e₀ := TauCeti.RoseQuiver.petal (0 : Fin 1)
  have he_ghost : leavittEdge K e₀ * leavittGhostEdge K e₀ = 1 := by
    have h := sum_rose_leavittEdge_mul_leavittGhostEdge K (n := 1)
    rwa [Fintype.sum_unique] at h
  have hghost_e : leavittGhostEdge K e₀ * leavittEdge K e₀ = 1 := by
    rw [rose_leavittGhostEdge_mul_leavittEdge, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hcomm_path : ∀ {u v : TauCeti.RoseQuiver 1} (p : Path u v),
      leavittEdge K e₀ * leavittPath K p = leavittPath K p * leavittEdge K e₀ := by
    intro u v p
    induction p with
    | nil =>
      cases u
      rw [leavittPath_nil, leavittVertex_roseQuiver_eq_one, mul_one, one_mul]
    | cons p f ih =>
      rename_i b c; cases b; cases c
      have hf : f = e₀ := Fin.ext (by omega)
      rw [leavittPath_cons, hf, ← mul_assoc, ih, mul_assoc]
  have hcomm_ghost : ∀ {u v : TauCeti.RoseQuiver 1} (q : Path u v),
      leavittEdge K e₀ * leavittGhostPath K q = leavittGhostPath K q * leavittEdge K e₀ := by
    intro u v q
    induction q with
    | nil =>
      cases u
      rw [leavittGhostPath_nil, leavittVertex_roseQuiver_eq_one, mul_one, one_mul]
    | cons q f ih =>
      rename_i b c; cases b; cases c
      have hf : f = e₀ := Fin.ext (by omega)
      calc leavittEdge K e₀ * leavittGhostPath K (q.cons f)
          = (leavittEdge K e₀ * leavittGhostEdge K e₀) * leavittGhostPath K q := by
              rw [leavittGhostPath_cons, hf, ← mul_assoc]
        _ = leavittGhostPath K q := by rw [he_ghost, one_mul]
        _ = (leavittGhostEdge K e₀ * leavittEdge K e₀) * leavittGhostPath K q := by
              rw [hghost_e, one_mul]
        _ = leavittGhostEdge K e₀ * (leavittGhostPath K q * leavittEdge K e₀) := by
              rw [mul_assoc, ih]
        _ = leavittGhostPath K (q.cons f) * leavittEdge K e₀ := by
              rw [leavittGhostPath_cons, hf, mul_assoc]
  have hz_cent : ∀ x : LeavittPathAlgebra K (TauCeti.RoseQuiver 1),
      leavittEdge K e₀ * x = x * leavittEdge K e₀ := by
    intro x
    obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective K (TauCeti.RoseQuiver 1) x
    conv_lhs => rw [← (cohnBasis K).linearCombination_repr a]
    conv_rhs => rw [← (cohnBasis K).linearCombination_repr a]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, mul_smul_comm, smul_mul_assoc, cohnBasis_apply, cohnMonomial_def, map_mul,
      cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath, ← mul_assoc, hcomm_path, mul_assoc,
      hcomm_ghost, ← mul_assoc]
  have hstar_eq := hcent (leavittEdge K e₀) hz_cent
  rw [star_leavittEdge] at hstar_eq
  have htr_e := leavittTraceMap_conj_pos K
    ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩ ⟨TauCeti.RoseQuiver.vertex, Path.nil⟩
  have htr_g := leavittTraceMap_conj_neg K
    ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩ ⟨TauCeti.RoseQuiver.vertex, Path.nil⟩
  dsimp only at htr_e htr_g
  rw [leavittPath_nil, leavittGhostPath_nil, leavittVertex_roseQuiver_eq_one,
    one_mul, mul_one, leavittPath_toPath] at htr_e
  rw [leavittPath_nil, leavittGhostPath_nil, leavittVertex_roseQuiver_eq_one,
    one_mul, mul_one, leavittGhostPath_toPath, hstar_eq, htr_e] at htr_g
  have hev := DFunLike.congr_fun (congrArg (fun p ↦ p.2.1) htr_g)
    (Quotient.mk (posClPathSetoid _) ⟨⟨TauCeti.RoseQuiver.vertex, e₀.toPath⟩, by simp⟩)
  simp at hev

/-- For every `n ≥ 1` and every field `K`, $\mathbf{K}_{L_K(R_n)} \neq
[\mathbf{K}_{L_K(R_n)}, \mathbf{K}_{L_K(R_n)}]$. -/
theorem skew_ne_lieBracket_roseQuiver {n : ℕ} [NeZero n] :
    skewSubmodule K (A := LeavittPathAlgebra K (TauCeti.RoseQuiver n)) ≠
      lieBracketSubmodule K
        (skewSubmodule K (A := LeavittPathAlgebra K (TauCeti.RoseQuiver n))) :=
  skewSubmodule_ne_lieBracket_of_hasCycle K (hasCycle_roseQuiver (n := n))

/-- For every `n ≥ 2` and every field `K`, `LeavittPathAlgebra K (TauCeti.RoseQuiver n)` is a
simple ring with an involution of the first kind and satisfies
$\mathbf{K}_{L_K(R_n)} \neq [\mathbf{K}_{L_K(R_n)}, \mathbf{K}_{L_K(R_n)}]$. -/
theorem roseQuiver_simple_and_skew_ne_lieBracket {n : ℕ} (hn : 2 ≤ n) :
    IsSimpleRing (LeavittPathAlgebra K (TauCeti.RoseQuiver n)) ∧
    IsInvolutionFirstKind K (LeavittPathAlgebra K (TauCeti.RoseQuiver n)) ∧
      skewSubmodule K (A := LeavittPathAlgebra K (TauCeti.RoseQuiver n)) ≠
        lieBracketSubmodule K
          (skewSubmodule K (A := LeavittPathAlgebra K (TauCeti.RoseQuiver n))) := by
  have _ : NeZero n := ⟨by omega⟩
  exact ⟨isSimpleRing_leavitt_roseQuiver K hn, isInvolutionFirstKind_leavitt_roseQuiver K hn,
    skewSubmodule_ne_lieBracket_of_hasCycle K (hasCycle_roseQuiver (n := n))⟩

/-- Over every field `K`, there exists a directed graph `E` containing a cycle (`TauCeti.RoseQuiver
2`) whose Leavitt path algebra is a simple ring with an involution of the first kind satisfying
$\mathbf{K}_{L_K(E)} \neq [\mathbf{K}_{L_K(E)}, \mathbf{K}_{L_K(E)}]$. -/
theorem exists_simple_hasCycle_leavitt_skew_ne_lieBracket :
    ∃ (E : Type) (_ : Quiver.{0} E),
      HasCycle E ∧
      IsSimpleRing (LeavittPathAlgebra K E) ∧
      IsInvolutionFirstKind K (LeavittPathAlgebra K E) ∧
      skewSubmodule K (A := LeavittPathAlgebra K E) ≠
        lieBracketSubmodule K (skewSubmodule K (A := LeavittPathAlgebra K E)) := by
  obtain ⟨hS, hI, hne⟩ := roseQuiver_simple_and_skew_ne_lieBracket K (n := 2) (by decide)
  exact ⟨TauCeti.RoseQuiver 2, inferInstance, hasCycle_roseQuiver (n := 2), hS, hI, hne⟩

/-- On the simple cyclic graph `TauCeti.RoseQuiver 2` ($R_2$) over any field `K`, the diagonal
span $\mathrm{span}_K \{\gamma y_v \gamma^*\}$ is strictly smaller than
$I \cap \mathbf{S}_{C_K(R_2)}$. -/
theorem ckIdeal_inter_symm_ne_span_diag_roseQuiver_two :
    ckIdealSubmodule K (E := TauCeti.RoseQuiver 2) ⊓
        symmSubmodule K (A := CohnPathAlgebra K (TauCeti.RoseQuiver 2)) ≠
      Submodule.span K (ckSymmDiagSet K (E := TauCeti.RoseQuiver 2)) := by
  intro heq
  rw [ckIdeal_inter_symm_eq_span_diag_iff K] at heq
  exact (heq TauCeti.RoseQuiver.vertex TauCeti.RoseQuiver.isRegularVertex_roseQuiver).false
    (TauCeti.RoseQuiver.petal (0 : Fin 2))

/-- On the simple cyclic graph `TauCeti.RoseQuiver 2` ($R_2$) over any field `K` with
`(2 : K) ≠ 0`, $I \cap \mathbf{K}_{C_K(R_2)} \neq 0$. -/
theorem ckIdeal_inter_skew_ne_bot_roseQuiver_two (h2 : (2 : K) ≠ 0) :
    ckIdealSubmodule K (E := TauCeti.RoseQuiver 2) ⊓
        skewSubmodule K (A := CohnPathAlgebra K (TauCeti.RoseQuiver 2)) ≠ ⊥ := by
  intro hbot
  rw [ckIdeal_inter_skew_eq_bot_iff K h2] at hbot
  exact (hbot TauCeti.RoseQuiver.vertex TauCeti.RoseQuiver.isRegularVertex_roseQuiver).false
    (TauCeti.RoseQuiver.petal (0 : Fin 2))

/-- On `TauCeti.RoseQuiver 2` ($R_2$) over any field `K` with `(2 : K) = 0`, the single-term vertex
sum in `CohnPathAlgebra K (TauCeti.RoseQuiver 2)` has nonzero coefficient and lies in
$\mathbf{K}_{C_K(R_2)}$, yet has odd length `1`. -/
theorem cohnMonomial_sum_skew_not_even_roseQuiver_two (h2 : (2 : K) = 0) :
    let v : TauCeti.RoseQuiver 2 := TauCeti.RoseQuiver.vertex
    let wt : Fin 1 → TauCeti.RoseQuiver 2 := fun _ ↦ v
    let t : ∀ i : Fin 1, TotalPathTo (wt i) := fun _ ↦ ⟨v, Path.nil⟩
    let q : ∀ i : Fin 1, TotalPathTo (wt i) := fun _ ↦ ⟨v, Path.nil⟩
    let b : Fin 1 → K := fun _ ↦ 1
    (∀ i : Fin 1, b i ≠ 0) ∧
    Function.Injective (fun i : Fin 1 ↦ (⟨wt i, t i, q i⟩ : GhostMonomialIndex _)) ∧
    (∑ i : Fin 1, b i • cohnMonomial K ⟨wt i, t i, q i⟩) ∈
      skewSubmodule K (A := CohnPathAlgebra K (TauCeti.RoseQuiver 2)) ∧
    ¬ ∃ l' : ℕ, 1 = 2 * l' :=
  cohnMonomial_sum_skew_not_even_of_two_eq_zero K h2 TauCeti.RoseQuiver.vertex

/-- On the simple cyclic Leavitt path algebra `LeavittPathAlgebra K (TauCeti.RoseQuiver 2)` over
any field `K`, the single-petal skew difference `e₀^* - e₀` is a conjugated closed-path skew pair
with nonzero coefficient sum (`c_{1,1} = 1 ≠ 0`) that lies in $\mathbf{K}_{L_K(R_2)}$ but outside
$[L_K(R_2), L_K(R_2)]$. -/
theorem unconstrained_skew_notMem_lieBracket_roseQuiver_two :
    let e₀ := (TauCeti.RoseQuiver.petal (0 : Fin 2)).toPath
    IsSimpleRing (LeavittPathAlgebra K (TauCeti.RoseQuiver 2)) ∧
    leavittGhostPath K e₀ - leavittPath K e₀ ∈
      skewSubmodule K (A := LeavittPathAlgebra K (TauCeti.RoseQuiver 2)) ∧
    leavittGhostPath K e₀ - leavittPath K e₀ =
      (1 : K) • (leavittPath K (Path.nil : Path TauCeti.RoseQuiver.vertex _) *
        leavittGhostPath K e₀ *
          leavittGhostPath K (Path.nil : Path TauCeti.RoseQuiver.vertex _) -
        leavittPath K (Path.nil : Path TauCeti.RoseQuiver.vertex _) *
          leavittPath K e₀ *
          leavittGhostPath K (Path.nil : Path TauCeti.RoseQuiver.vertex _)) ∧
    leavittGhostPath K e₀ - leavittPath K e₀ ∉
      lieBracketSubmodule K
        (⊤ : Submodule K (LeavittPathAlgebra K (TauCeti.RoseQuiver 2))) :=
  ⟨isSimpleRing_leavitt_roseQuiver K (by decide : 2 ≤ 2),
    leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top K
      (TauCeti.RoseQuiver.petal (0 : Fin 2)).toPath (by simp)⟩

end RoseQuiverExample

end Papers.arxiv_2503_19291
