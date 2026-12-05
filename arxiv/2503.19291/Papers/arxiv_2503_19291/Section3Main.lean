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

public import Papers.arxiv_2503_19291.Section3Mesyan

/-!
# Characterization of $\mathbf{K}_{\mathcal{L}} \cap [\mathcal{L}, \mathcal{L}]$ and Main Negative
Answer to Herstein's Question

This module formalizes the structural lemmas on skew-symmetric sums in `CohnPathAlgebra`, the
complete characterization of $\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)]$, the acyclic
specialization, and the main cycle criterion $\mathrm{HasCycle}(E) \implies \mathbf{K}_{L_K(E)} \neq
[\mathbf{K}_{L_K(E)}, \mathbf{K}_{L_K(E)}]$ from Section 3 of *Lie Algebras of Skew-Symmetric
Elements in Simple Leavitt path algebras* (`arXiv:2503.19291`), proved in Lean with standard
axioms:

1. **Pairing of skew-symmetric monomial sums in `CohnPathAlgebra`**:
   `exists_even_pairing_of_sum_cohnMonomial_mem_skew` (pairing under
   `(2 : K) ≠ 0 ∨ ∀ i, t i ≠ q i`), its characteristic-`≠ 2` specialization
   `exists_even_pairing_of_sum_cohnMonomial_mem_skew_of_ringChar_ne_two`, and the characteristic-`2`
   counterexample `cohnMonomial_sum_skew_not_even_of_two_eq_zero` to the un-repaired parity claim.
2. **Pairing of skew-symmetric closed-path conjugation sums in `CohnPathAlgebra`**:
   `exists_conj_pairing_of_sum_posClPath_mem_skew` (over every field `K`, including `char(K) = 2`).
3. **Characterization of $\mathbf{K}_{\mathcal{L}}$ and $\mathbf{K}_{\mathcal{L}} \cap
   [\mathcal{L}, \mathcal{L}]$**:
   `mem_skewSubmodule_leavitt_iff_ne_two`, the repaired characterizations
   `mem_skew_inter_lieBracket_top_iff_ne_two` and `mem_skew_inter_lieBracket_top_iff_two` (plus
   `ringChar` variants), and counterexamples
   `leavittVertex_mem_skew_and_not_exists_balanced_decomp_of_notMem_bSpan`,
   `leavittVertex_mem_skew_and_not_exists_balanced_decomp_threePath`, and
   `leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top` documenting the missing
   `∩ [L, L]` and zero-block-sum hypotheses.
4. **Acyclic graphs, graphs with cycles, and simple Leavitt path algebras**:
   `skew_inf_lieBracket_top_eq_skew_of_not_hasCycle`,
   `mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_two`, and
   `skewSubmodule_ne_lieBracket_of_hasCycle` (which proves `\label{corollary_3.8}` and strictly
   generalizes `\label{label_theorem_main}` by omitting the redundant `IsSimpleRing` hypothesis).

## Main declarations

* `Papers.arxiv_2503_19291.exists_even_pairing_of_sum_cohnMonomial_mem_skew`,
  `Papers.arxiv_2503_19291.exists_even_pairing_of_sum_cohnMonomial_mem_skew_of_ringChar_ne_two`,
  `Papers.arxiv_2503_19291.cohnMonomial_sum_skew_not_even_of_two_eq_zero`.
* `Papers.arxiv_2503_19291.exists_conj_pairing_of_sum_posClPath_mem_skew`.
* `Papers.arxiv_2503_19291.mem_skewSubmodule_leavitt_iff_ne_two`,
  `Papers.arxiv_2503_19291.mem_skew_inter_lieBracket_top_iff_ne_two`,
  `Papers.arxiv_2503_19291.mem_skew_inter_lieBracket_top_iff_two`,
  `Papers.arxiv_2503_19291.leavittVertex_mem_skew_and_not_exists_balanced_decomp_of_notMem_bSpan`,
  `Papers.arxiv_2503_19291.leavittVertex_mem_skew_and_not_exists_balanced_decomp_threePath`,
  `Papers.arxiv_2503_19291.leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top`.
* `Papers.arxiv_2503_19291.skew_inf_lieBracket_top_eq_skew_of_not_hasCycle`,
  `Papers.arxiv_2503_19291.mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_two`,
  `Papers.arxiv_2503_19291.skewSubmodule_ne_lieBracket_of_hasCycle`.

## Source correspondence

* `\label{lemma_3.4}`: `exists_even_pairing_of_sum_cohnMonomial_mem_skew`,
  `exists_even_pairing_of_sum_cohnMonomial_mem_skew_of_ringChar_ne_two`,
  `cohnMonomial_sum_skew_not_even_of_two_eq_zero`.
* `\label{lemma_3.5}`: `exists_conj_pairing_of_sum_posClPath_mem_skew`.
* `\label{theorem_3.6}`: `mem_skewSubmodule_leavitt_iff_ne_two`,
  `mem_skew_inter_lieBracket_top_iff_ne_two`,
  `mem_skew_inter_lieBracket_top_iff_of_ringChar_ne_two`,
  `mem_skew_inter_lieBracket_top_iff_two`, `mem_skew_inter_lieBracket_top_iff_of_ringChar_eq_two`,
  `leavittVertex_mem_skew_and_not_exists_balanced_decomp_of_notMem_bSpan`,
  `leavittVertex_mem_skew_and_not_exists_balanced_decomp_threePath`,
  `leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top`.
* `\label{corollary_3.7}`: `skew_inf_lieBracket_top_eq_skew_of_not_hasCycle`,
  `skew_inf_lieBracket_top_eq_skew_of_not_hasCycle_of_ringChar_ne_two`,
  `mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_two`,
  `mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_of_ringChar_eq_two`.
* `\label{corollary_3.8}`: `skewSubmodule_ne_lieBracket_of_hasCycle`.
* `\label{label_theorem_main}`: `skewSubmodule_ne_lieBracket_of_hasCycle` (generalizes by dropping
  `IsSimpleRing`).

## Formalization Notes

* `\label{lemma_3.4}` (`arXiv:2503.19291v1`, Section 3): in characteristic `2`, a single vertex
  idempotent $x = v = v v^* \in \mathbf{K}_{C_K(E)}$ has $l = 1$ nonzero term, which is odd;
  see `cohnMonomial_sum_skew_not_even_of_two_eq_zero` and
  `exists_even_pairing_of_sum_cohnMonomial_mem_skew`.
* `\label{theorem_3.6}` (`arXiv:2503.19291v1`, Section 3): the displayed theorem statement writes
  $x \in \mathbf{K}_{\mathcal{L}}$ instead of $x \in \mathbf{K}_{\mathcal{L}} \cap
  [\mathcal{L}, \mathcal{L}]$ and omits Condition (2) ($\sum_{j=1}^{m_i} c_{ij} = 0$) from the
  characterization of $\mathbf{K}_{\mathcal{L}} \cap [\mathcal{L}, \mathcal{L}]$; see
  `leavittVertex_mem_skew_and_not_exists_balanced_decomp_threePath`,
  `leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top`,
  `mem_skew_inter_lieBracket_top_iff_ne_two`, and `mem_skew_inter_lieBracket_top_iff_two`.
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver

universe u v w

/-! ### 1. Fixed-point-free involutions and skew-symmetric monomial sums in `CohnPathAlgebra` -/

section CohnSkewLemmas

private theorem list_sum_get {α M : Type*} [AddCommMonoid M] (L : List α) (g : α → M) :
    (L.map g).sum = ∑ j : Fin L.length, g L[j] := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun j : Fin (tl.length + 1) ↦ g ((a :: tl)[j])).symm

private theorem fpf_involution_finset_partition {α M : Type*} [AddCommMonoid M]
    (σ : α → α) (hinv : ∀ a, σ (σ a) = a) (hne : ∀ a, σ a ≠ a) (g : α → M)
    (s : Finset α) (hclosed : ∀ a ∈ s, σ a ∈ s) :
    ∃ L : List α, L.Nodup ∧ (∀ a ∈ L, a ∈ s) ∧ s.card = 2 * L.length ∧
      ∑ a ∈ s, g a = ∑ j : Fin L.length, (g L[j] + g (σ L[j])) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hemp : s = ∅
    · subst hemp
      exact ⟨[], List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h), by simp, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsa : σ a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne a, hclosed a ha⟩
      let t := (s.erase a).erase (σ a)
      have ht_sub : t ⊂ s := (Finset.erase_ssubset hsa).trans (Finset.erase_ssubset ha)
      have ht_closed : ∀ x ∈ t, σ x ∈ t := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase] at hx ⊢
        refine ⟨fun heq ↦ hx.2.1 (by rw [← hinv x, heq, hinv a]),
          fun heq ↦ hx.1 (by rw [← hinv x, heq]), hclosed x hx.2.2⟩
      obtain ⟨L, hnd, hmemL, hcard, hsum⟩ := ih t ht_sub ht_closed
      have ha_notMem : a ∉ L := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hmemL a h))).1 rfl
      refine ⟨a :: L, List.nodup_cons.mpr ⟨ha_notMem, hnd⟩, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact ha
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmemL x hxL))
      · have hc1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        have hc2 : t.card + 1 = (s.erase a).card := Finset.card_erase_add_one hsa
        rw [List.length_cons]; omega
      · rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase (s.erase a) _ hsa,
          ← add_assoc, hsum]
        exact (Fin.sum_univ_succ fun j : Fin (L.length + 1) ↦
          g ((a :: L)[j]) + g (σ ((a :: L)[j]))).symm

variable (K : Type w) {E : Type u} [Field K] [Quiver.{v} E]

private theorem cohnBasis_repr_sum_monomial {ι : Type*} [Fintype ι]
    (f : ι → GhostMonomialIndex E) (b : ι → K)
    (m : GhostMonomialIndex E) [DecidablePred (fun i ↦ f i = m)] :
    (cohnBasis K).repr (∑ i : ι, b i • cohnMonomial K (f i)) m =
      ∑ i ∈ Finset.univ.filter (fun i ↦ f i = m), b i := by
  classical
  rw [map_sum, finset_sum_finsupp_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← cohnBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : f i = m
  · simp [h]
  · simp [h]

private theorem cohnBasis_repr_sum_monomial_apply {ι : Type*} [Fintype ι]
    (f : ι → GhostMonomialIndex E) (hf : Function.Injective f) (b : ι → K) (i : ι) :
    (cohnBasis K).repr (∑ k : ι, b k • cohnMonomial K (f k)) (f i) = b i := by
  classical
  rw [cohnBasis_repr_sum_monomial K f b (f i)]
  have hflt : Finset.univ.filter (fun k ↦ f k = f i) = {i} := by
    ext k; simp [hf.eq_iff]
  rw [hflt, Finset.sum_singleton]

/-- Counterexample in characteristic `2` to even-length pairing of skew-symmetric monomial sums:
for any field `K` with `(2 : K) = 0` and any vertex `v : E`, the single-term sum
`x = 1 • (v * v*) = cohnVertex K v` ($l = 1$) has nonzero coefficient and lies in
$\mathbf{K}_{C_K(E)}$, yet $1$ is not even. -/
theorem cohnMonomial_sum_skew_not_even_of_two_eq_zero (h2 : (2 : K) = 0) (v : E) :
    let wt : Fin 1 → E := fun _ ↦ v
    let t : ∀ i : Fin 1, TotalPathTo (wt i) := fun _ ↦ ⟨v, Path.nil⟩
    let q : ∀ i : Fin 1, TotalPathTo (wt i) := fun _ ↦ ⟨v, Path.nil⟩
    let b : Fin 1 → K := fun _ ↦ 1
    (∀ i : Fin 1, b i ≠ 0) ∧
    Function.Injective (fun i : Fin 1 ↦ (⟨wt i, t i, q i⟩ : GhostMonomialIndex E)) ∧
    (∑ i : Fin 1, b i • cohnMonomial K ⟨wt i, t i, q i⟩) ∈
      skewSubmodule K (A := CohnPathAlgebra K E) ∧
    ¬ ∃ l' : ℕ, 1 = 2 * l' := by
  refine ⟨fun _ ↦ one_ne_zero, fun i j _ ↦ Subsingleton.elim i j, ?_, by rintro ⟨l', h⟩; omega⟩
  rw [Fin.sum_univ_one, one_smul, cohnMonomial_def, cohnPath_nil, cohnGhostPath_nil,
    cohnVertex_mul_self, mem_skewSubmodule_iff, star_cohnVertex]
  have h0 : (2 : K) • cohnVertex K v = 0 := by rw [h2, zero_smul]
  rw [two_smul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Repaired pairing lemma for skew-symmetric monomial sums in `CohnPathAlgebra K E`:
if $x = \sum_{i=1}^l b_i t_i q_i^* \in \mathbf{K}_{C_K(E)}$ is a sum of pairwise distinct basis
monomials with nonzero coefficients $b_i \neq 0$, and either `(2 : K) ≠ 0` or every term is
off-diagonal (`∀ i, t i ≠ q i`), then $l = 2 l'$ is even and there exists an injective selection
`idx : Fin l' ↪ Fin l` such that
$x = \sum_{j=1}^{l'} b_{i_j} (t_{i_j} q_{i_j}^* - q_{i_j} t_{i_j}^*)$. -/
theorem exists_even_pairing_of_sum_cohnMonomial_mem_skew {l : ℕ}
    (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i)) (b : Fin l → K)
    (hb : ∀ i : Fin l, b i ≠ 0)
    (hinj : Function.Injective (fun i : Fin l ↦ (⟨wt i, t i, q i⟩ : GhostMonomialIndex E)))
    (hskew : (∑ i : Fin l, b i • cohnMonomial K ⟨wt i, t i, q i⟩) ∈
      skewSubmodule K (A := CohnPathAlgebra K E))
    (hoff : (2 : K) ≠ 0 ∨ ∀ i : Fin l, t i ≠ q i) :
    ∃ (l' : ℕ) (idx : Fin l' ↪ Fin l), l = 2 * l' ∧
      (∑ i : Fin l, b i • cohnMonomial K ⟨wt i, t i, q i⟩) =
        ∑ j : Fin l', b (idx j) •
          (cohnMonomial K ⟨wt (idx j), t (idx j), q (idx j)⟩ -
            cohnMonomial K ⟨wt (idx j), q (idx j), t (idx j)⟩) := by
  classical
  let f : Fin l → GhostMonomialIndex E := fun i ↦ ⟨wt i, t i, q i⟩
  let x := ∑ i : Fin l, b i • cohnMonomial K (f i)
  have hx0 : x + star x = 0 := by
    rw [add_comm]; exact add_eq_zero_iff_eq_neg.mpr ((mem_skewSubmodule_iff K).mp hskew)
  have hex_pair : ∀ i : Fin l, ∃ j : Fin l, f j = (f i).swap ∧ b j = -b i ∧ j ≠ i := by
    intro i
    have hrepr : (cohnBasis K).repr (x + star x) (f i) = 0 := by
      rw [hx0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [map_add, Finsupp.add_apply, cohnBasis_repr_star,
      cohnBasis_repr_sum_monomial_apply K f hinj b i] at hrepr
    have hsw_val : (cohnBasis K).repr x (f i).swap = -b i :=
      eq_neg_of_add_eq_zero_right hrepr
    rw [cohnBasis_repr_sum_monomial K f b (f i).swap] at hsw_val
    have hne0 : -b i ≠ 0 := neg_ne_zero.mpr (hb i)
    obtain ⟨j, hj_mem, -⟩ :
        ∃ j ∈ Finset.univ.filter (fun k ↦ f k = (f i).swap), b j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne0 (hsw_val.symm.trans (Finset.sum_eq_zero hall))
    have hfj : f j = (f i).swap := (Finset.mem_filter.mp hj_mem).2
    have hflt_eq : Finset.univ.filter (fun k ↦ f k = (f i).swap) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk ↦ hinj (hk.trans hfj.symm), fun hk ↦ hk ▸ hfj⟩
    rw [hflt_eq, Finset.sum_singleton] at hsw_val
    refine ⟨j, hfj, hsw_val, fun hji ↦ ?_⟩
    subst hji
    rcases hoff with h2 | hneq
    · have h2b : (2 : K) * b j = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hsw_val
      exact hb j ((mul_eq_zero.mp h2b).resolve_left h2)
    · have htq : t j = q j := (Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj hfj).2)).1
      exact hneq j htq
  let σ : Fin l → Fin l := fun i ↦ Classical.choose (hex_pair i)
  have hσ_f : ∀ i, f (σ i) = (f i).swap := fun i ↦ (Classical.choose_spec (hex_pair i)).1
  have hσ_b : ∀ i, b (σ i) = -b i := fun i ↦ (Classical.choose_spec (hex_pair i)).2.1
  have hσ_ne : ∀ i, σ i ≠ i := fun i ↦ (Classical.choose_spec (hex_pair i)).2.2
  have hσ_inv : ∀ i, σ (σ i) = i := fun i ↦
    hinj ((hσ_f (σ i)).trans ((congrArg GhostMonomialIndex.swap (hσ_f i)).trans
      (GhostMonomialIndex.swap_swap (f i))))
  obtain ⟨L, hnd, -, hcard, hsum⟩ :=
    fpf_involution_finset_partition σ hσ_inv hσ_ne (fun i ↦ b i • cohnMonomial K (f i))
      Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  let idx : Fin L.length ↪ Fin l :=
    ⟨fun j ↦ L[j], fun j₁ j₂ h ↦ Fin.ext ((hnd.getElem_inj_iff).mp h)⟩
  refine ⟨L.length, idx, hcard, ?_⟩
  change ∑ i ∈ Finset.univ, b i • cohnMonomial K (f i) = _
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmon_eq : cohnMonomial K (f (σ (idx j))) =
      cohnMonomial K ⟨wt (idx j), q (idx j), t (idx j)⟩ := by
    rw [hσ_f]; rfl
  change b (idx j) • cohnMonomial K (f (idx j)) + b (σ (idx j)) • cohnMonomial K (f (σ (idx j))) = _
  rw [hσ_b, hmon_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub]

/-- Over a field `K` with `ringChar K ≠ 2`, every skew-symmetric sum of pairwise distinct nonzero
`CohnPathAlgebra` basis monomials has even length and pairs into differences
$b_{i_j} (t_{i_j} q_{i_j}^* - q_{i_j} t_{i_j}^*)$. -/
theorem exists_even_pairing_of_sum_cohnMonomial_mem_skew_of_ringChar_ne_two
    (hchar : ringChar K ≠ 2) {l : ℕ}
    (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i)) (b : Fin l → K)
    (hb : ∀ i : Fin l, b i ≠ 0)
    (hinj : Function.Injective (fun i : Fin l ↦ (⟨wt i, t i, q i⟩ : GhostMonomialIndex E)))
    (hskew : (∑ i : Fin l, b i • cohnMonomial K ⟨wt i, t i, q i⟩) ∈
      skewSubmodule K (A := CohnPathAlgebra K E)) :
    ∃ (l' : ℕ) (idx : Fin l' ↪ Fin l), l = 2 * l' ∧
      (∑ i : Fin l, b i • cohnMonomial K ⟨wt i, t i, q i⟩) =
        ∑ j : Fin l', b (idx j) •
          (cohnMonomial K ⟨wt (idx j), t (idx j), q (idx j)⟩ -
            cohnMonomial K ⟨wt (idx j), q (idx j), t (idx j)⟩) :=
  exists_even_pairing_of_sum_cohnMonomial_mem_skew K wt t q b hb hinj hskew
    (Or.inl fun h2 ↦
      hchar (ringChar.eq_iff.mpr (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2)))

private theorem exists_swap_partner_of_add_star_eq_zero {P Q : Type*} [Fintype P] [Fintype Q]
    {posIdx : P → GhostMonomialIndex E} {negIdx : Q → GhostMonomialIndex E}
    (hpos_inj : Function.Injective posIdx) (hneg_inj : Function.Injective negIdx)
    {c : P → K} {d : Q → K} (hc : ∀ p, c p ≠ 0)
    (hdisj : ∀ p q, posIdx p ≠ negIdx q)
    (hpos_swap : ∀ p p', posIdx p' ≠ (posIdx p).swap)
    (hx0 : ((∑ p : P, c p • cohnMonomial K (posIdx p)) +
        (∑ q : Q, d q • cohnMonomial K (negIdx q))) +
      star ((∑ p : P, c p • cohnMonomial K (posIdx p)) +
        (∑ q : Q, d q • cohnMonomial K (negIdx q))) = 0)
    (p : P) :
    ∃ q : Q, (negIdx q).swap = posIdx p ∧ d q = -c p := by
  classical
  have hr0 : (cohnBasis K).repr (((∑ p' : P, c p' • cohnMonomial K (posIdx p')) +
        (∑ q : Q, d q • cohnMonomial K (negIdx q))) +
      star ((∑ p' : P, c p' • cohnMonomial K (posIdx p')) +
        (∑ q : Q, d q • cohnMonomial K (negIdx q)))) (posIdx p) = 0 := by
    rw [hx0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [map_add, Finsupp.add_apply, cohnBasis_repr_star, map_add,
    Finsupp.add_apply, Finsupp.add_apply,
    cohnBasis_repr_sum_monomial_apply K posIdx hpos_inj c p] at hr0
  have hneg_at_pos : (cohnBasis K).repr (∑ q : Q, d q • cohnMonomial K (negIdx q))
      (posIdx p) = 0 := by
    rw [cohnBasis_repr_sum_monomial K negIdx d (posIdx p)]
    exact Finset.sum_eq_zero fun q hq ↦ absurd (Finset.mem_filter.mp hq).2.symm (hdisj p q)
  have hpos_at_swap : (cohnBasis K).repr (∑ p' : P, c p' • cohnMonomial K (posIdx p'))
      (posIdx p).swap = 0 := by
    rw [cohnBasis_repr_sum_monomial K posIdx c (posIdx p).swap]
    exact Finset.sum_eq_zero fun p' hp' ↦
      absurd (Finset.mem_filter.mp hp').2 (hpos_swap p p')
  rw [hneg_at_pos, add_zero, hpos_at_swap, zero_add,
    cohnBasis_repr_sum_monomial K negIdx d (posIdx p).swap] at hr0
  have hd_sum : ∑ q ∈ Finset.univ.filter (fun q ↦ negIdx q = (posIdx p).swap), d q = -c p :=
    eq_neg_of_add_eq_zero_right hr0
  obtain ⟨q, hq_mem, -⟩ :
      ∃ q ∈ Finset.univ.filter (fun q ↦ negIdx q = (posIdx p).swap), d q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact neg_ne_zero.mpr (hc p) (hd_sum.symm.trans (Finset.sum_eq_zero hall))
  have hnq : negIdx q = (posIdx p).swap := (Finset.mem_filter.mp hq_mem).2
  have hflt : Finset.univ.filter (fun q' ↦ negIdx q' = (posIdx p).swap) = {q} := by
    ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hq' ↦ hneg_inj (hq'.trans hnq.symm), fun hq' ↦ hq' ▸ hnq⟩
  rw [hflt, Finset.sum_singleton] at hd_sum
  exact ⟨q, by rw [hnq, GhostMonomialIndex.swap_swap], hd_sum⟩

private theorem exists_swap_equiv_of_bipartite_skew {P Q : Type*} [Fintype P] [Fintype Q]
    {posIdx : P → GhostMonomialIndex E} {negIdx : Q → GhostMonomialIndex E}
    (hpos_inj : Function.Injective posIdx) (hneg_inj : Function.Injective negIdx)
    {c : P → K} {d : Q → K} (hc : ∀ p, c p ≠ 0) (hd : ∀ q, d q ≠ 0)
    (hdisj : ∀ p q, posIdx p ≠ negIdx q)
    (hpos_swap : ∀ p p', posIdx p' ≠ (posIdx p).swap)
    (hneg_swap : ∀ q q', negIdx q' ≠ (negIdx q).swap)
    (hx0 : ((∑ p : P, c p • cohnMonomial K (posIdx p)) +
        (∑ q : Q, d q • cohnMonomial K (negIdx q))) +
      star ((∑ p : P, c p • cohnMonomial K (posIdx p)) +
        (∑ q : Q, d q • cohnMonomial K (negIdx q))) = 0) :
    ∃ Φ : P ≃ Q, (∀ p : P, (negIdx (Φ p)).swap = posIdx p) ∧ (∀ p : P, d (Φ p) = -c p) := by
  classical
  have hex_Q : ∀ p : P, ∃ q : Q, (negIdx q).swap = posIdx p ∧ d q = -c p :=
    exists_swap_partner_of_add_star_eq_zero K hpos_inj hneg_inj hc hdisj hpos_swap hx0
  have hx0' : ((∑ q : Q, d q • cohnMonomial K (negIdx q)) +
        (∑ p : P, c p • cohnMonomial K (posIdx p))) +
      star ((∑ q : Q, d q • cohnMonomial K (negIdx q)) +
        (∑ p : P, c p • cohnMonomial K (posIdx p))) = 0 := by
    rw [add_comm (∑ q : Q, d q • cohnMonomial K (negIdx q))
      (∑ p : P, c p • cohnMonomial K (posIdx p)), hx0]
  have hex_P : ∀ q : Q, ∃ p : P, (negIdx q).swap = posIdx p := fun q ↦ by
    obtain ⟨p, hp, -⟩ := exists_swap_partner_of_add_star_eq_zero K hneg_inj hpos_inj hd
      (fun q' p' h ↦ hdisj p' q' h.symm) hneg_swap hx0' q
    exact ⟨p, by rw [← hp, GhostMonomialIndex.swap_swap]⟩
  refine ⟨{ toFun := fun p ↦ Classical.choose (hex_Q p)
            invFun := fun q ↦ Classical.choose (hex_P q)
            left_inv := fun p ↦ hpos_inj <|
              (Classical.choose_spec (hex_P (Classical.choose (hex_Q p)))).symm.trans
                (Classical.choose_spec (hex_Q p)).1
            right_inv := fun q ↦ hneg_inj <| GhostMonomialIndex.swap_injective <|
              (Classical.choose_spec (hex_Q (Classical.choose (hex_P q)))).1.trans
                (Classical.choose_spec (hex_P q)).symm },
    fun p ↦ (Classical.choose_spec (hex_Q p)).1,
    fun p ↦ (Classical.choose_spec (hex_Q p)).2⟩

/-- **Pairing of skew-symmetric closed-path conjugation sums in `CohnPathAlgebra`** (over any field
`K`, including `char(K) = 2`): if
$x = \sum_{i=1}^m \sum_{j=1}^{m_i} c_{ij} x_{ij} y_{ij} x_{ij}^* +
\sum_{k=1}^n \sum_{l=1}^{n_k} d_{kl} z_{kl} w_{kl}^* z_{kl}^* \in \mathbf{K}_{C_K(E)}$
has $m_i, n_k \ge 1$, nonzero coefficients $c_{ij}, d_{kl} \neq 0$, pairwise distinct basis
monomials, and cyclic-equivalence grouping on `y` and `w`, then $m = n$, there exist bijections
`σ : Fin m ≃ Fin n` and `τ : ∀ i, Fin (mLen i) ≃ Fin (nLen (σ i))` with $m_i = n_{\sigma(i)}$,
$w_{\sigma(i),\tau_i(j)} = y_{ij}$, $z_{\sigma(i),\tau_i(j)} \asymp x_{ij}$, and
$d_{\sigma(i),\tau_i(j)} = -c_{ij}$, and
$x = \sum_{i=1}^m \sum_{j=1}^{m_i} c_{ij} (x_{ij} y_{ij} x_{ij}^* - x_{ij} y_{ij}^* x_{ij}^*)$. -/
theorem exists_conj_pairing_of_sum_posClPath_mem_skew {m n : ℕ}
    {mLen : Fin m → ℕ} {nLen : Fin n → ℕ}
    (hm_pos : ∀ i : Fin m, 0 < mLen i) (hn_pos : ∀ k : Fin n, 0 < nLen k)
    (c : ∀ i : Fin m, Fin (mLen i) → K) (d : ∀ k : Fin n, Fin (nLen k) → K)
    (hc : ∀ i j, c i j ≠ 0) (hd : ∀ k l, d k l ≠ 0)
    (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
    (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1)
    (wP : ∀ k : Fin n, Fin (nLen k) → PosClPath E)
    (zP : ∀ (k : Fin n) (l : Fin (nLen k)), TotalPathTo (wP k l).1.1)
    (hy : ∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i')
    (hw : ∀ k l k' l', ClPathEquiv (wP k l).1 (wP k' l').1 ↔ k = k')
    (hpos_inj : Function.Injective (fun p : Σ i : Fin m, Fin (mLen i) ↦
      (⟨(yP p.1 p.2).1.1, ⟨(xP p.1 p.2).1, (xP p.1 p.2).2.comp (yP p.1 p.2).1.2⟩,
        xP p.1 p.2⟩ : GhostMonomialIndex E)))
    (hneg_inj : Function.Injective (fun q : Σ k : Fin n, Fin (nLen k) ↦
      (⟨(wP q.1 q.2).1.1, zP q.1 q.2,
        ⟨(zP q.1 q.2).1, (zP q.1 q.2).2.comp (wP q.1 q.2).1.2⟩⟩ : GhostMonomialIndex E)))
    {x : CohnPathAlgebra K E}
    (hx : x =
      (∑ i : Fin m, ∑ j : Fin (mLen i),
        c i j • (cohnPath K (xP i j).2 * cohnPath K (yP i j).1.2 * cohnGhostPath K (xP i j).2)) +
      (∑ k : Fin n, ∑ l : Fin (nLen k),
        d k l • (cohnPath K (zP k l).2 * cohnGhostPath K (wP k l).1.2 *
          cohnGhostPath K (zP k l).2)))
    (hskew : x ∈ skewSubmodule K (A := CohnPathAlgebra K E)) :
    m = n ∧
    (∃ (σ : Fin m ≃ Fin n) (τ : ∀ i : Fin m, Fin (mLen i) ≃ Fin (nLen (σ i))),
      (∀ i : Fin m, mLen i = nLen (σ i)) ∧
      (∀ (i : Fin m) (j : Fin (mLen i)),
        wP (σ i) (τ i j) = yP i j ∧ zP (σ i) (τ i j) ≍ xP i j ∧
        d (σ i) (τ i j) = -c i j)) ∧
    x = ∑ i : Fin m, ∑ j : Fin (mLen i),
      c i j • (cohnPath K (xP i j).2 * cohnPath K (yP i j).1.2 * cohnGhostPath K (xP i j).2 -
        cohnPath K (xP i j).2 * cohnGhostPath K (yP i j).1.2 * cohnGhostPath K (xP i j).2) := by
  classical
  let P := Σ i : Fin m, Fin (mLen i)
  let Q := Σ k : Fin n, Fin (nLen k)
  let posIdx : P → GhostMonomialIndex E := fun p ↦
    ⟨(yP p.1 p.2).1.1, ⟨(xP p.1 p.2).1, (xP p.1 p.2).2.comp (yP p.1 p.2).1.2⟩, xP p.1 p.2⟩
  let negIdx : Q → GhostMonomialIndex E := fun q ↦
    ⟨(wP q.1 q.2).1.1, zP q.1 q.2, ⟨(zP q.1 q.2).1, (zP q.1 q.2).2.comp (wP q.1 q.2).1.2⟩⟩
  have hdisj : ∀ (p : P) (q : Q), posIdx p ≠ negIdx q := by
    intro p q heq
    have h1 := congrArg (fun m : GhostMonomialIndex E ↦ m.2.1.2.length) heq
    have h2 := congrArg (fun m : GhostMonomialIndex E ↦ m.2.2.2.length) heq
    dsimp only [posIdx, negIdx] at h1 h2
    rw [Path.length_comp] at h1 h2
    have hyp := (yP p.1 p.2).2
    have hwp := (wP q.1 q.2).2
    omega
  have hx_sigma : x =
      (∑ p : P, c p.1 p.2 • cohnMonomial K (posIdx p)) +
      (∑ q : Q, d q.1 q.2 • cohnMonomial K (negIdx q)) := by
    rw [hx, Fintype.sum_sigma, Fintype.sum_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← cohnPath_comp]; rfl
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_assoc, ← cohnGhostPath_comp]; rfl
  have hswap_mk : ∀ {w : E} (α β : TotalPathTo w),
      GhostMonomialIndex.swap (⟨w, α, β⟩ : GhostMonomialIndex E) = ⟨w, β, α⟩ := fun _ _ ↦ rfl
  have hpos_not_swap : ∀ p p' : P, posIdx p' ≠ (posIdx p).swap := by
    intro p p' heq
    dsimp only [posIdx] at heq; rw [hswap_mk] at heq
    have h1 := congrArg (fun m : GhostMonomialIndex E ↦ m.2.1.2.length) heq
    have h2 := congrArg (fun m : GhostMonomialIndex E ↦ m.2.2.2.length) heq
    dsimp only at h1 h2; rw [Path.length_comp] at h1 h2
    have hyp := (yP p.1 p.2).2; have hyp' := (yP p'.1 p'.2).2; omega
  have hneg_not_swap : ∀ q q' : Q, negIdx q' ≠ (negIdx q).swap := by
    intro q q' heq
    dsimp only [negIdx] at heq; rw [hswap_mk] at heq
    have h1 := congrArg (fun m : GhostMonomialIndex E ↦ m.2.1.2.length) heq
    have h2 := congrArg (fun m : GhostMonomialIndex E ↦ m.2.2.2.length) heq
    dsimp only at h1 h2; rw [Path.length_comp] at h1 h2
    have hwp := (wP q.1 q.2).2; have hwp' := (wP q'.1 q'.2).2; omega
  have hx0 : ((∑ p : P, c p.1 p.2 • cohnMonomial K (posIdx p)) +
        (∑ q : Q, d q.1 q.2 • cohnMonomial K (negIdx q))) +
      star ((∑ p : P, c p.1 p.2 • cohnMonomial K (posIdx p)) +
        (∑ q : Q, d q.1 q.2 • cohnMonomial K (negIdx q))) = 0 := by
    rw [← hx_sigma, add_comm]
    exact add_eq_zero_iff_eq_neg.mpr ((mem_skewSubmodule_iff K).mp hskew)
  obtain ⟨Φ, hΦ_idx, hΦ_coeff⟩ := exists_swap_equiv_of_bipartite_skew K hpos_inj hneg_inj
    (fun p ↦ hc p.1 p.2) (fun q ↦ hd q.1 q.2) hdisj hpos_not_swap hneg_not_swap hx0
  have hΦ_eq : ∀ p : P, wP (Φ p).1 (Φ p).2 = yP p.1 p.2 ∧ zP (Φ p).1 (Φ p).2 ≍ xP p.1 p.2 := by
    intro p
    have hextract : ∀ {v₁ v₂ : E} {y₁ : Path v₁ v₁} {y₂ : Path v₂ v₂}
        {hy₁ : 0 < y₁.length} {hy₂ : 0 < y₂.length}
        {x₁ : TotalPathTo v₁} {x₂ : TotalPathTo v₂},
        (⟨v₁, ⟨x₁.1, x₁.2.comp y₁⟩, x₁⟩ : GhostMonomialIndex E) =
          ⟨v₂, ⟨x₂.1, x₂.2.comp y₂⟩, x₂⟩ →
        (⟨⟨v₁, y₁⟩, hy₁⟩ : PosClPath E) = ⟨⟨v₂, y₂⟩, hy₂⟩ ∧ x₁ ≍ x₂ := by
      rintro v₁ v₂ y₁ y₂ hy₁ hy₂ ⟨u₁, p₁⟩ ⟨u₂, p₂⟩ hm
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj hm
      obtain ⟨hpL, hpR⟩ := Prod.ext_iff.mp (eq_of_heq hp)
      obtain ⟨rfl, hp₂_eq⟩ := Sigma.mk.inj hpR
      obtain rfl := eq_of_heq hp₂_eq
      obtain ⟨-, hcomp⟩ := Sigma.mk.inj hpL
      have hy_eq := Path.comp_injective_right p₁ (eq_of_heq hcomp)
      subst hy_eq
      exact ⟨rfl, HEq.rfl⟩
    exact hextract (hΦ_idx p)
  let σ_to : Fin m → Fin n := fun i ↦ (Φ ⟨i, ⟨0, hm_pos i⟩⟩).1
  let σ_inv : Fin n → Fin m := fun k ↦ (Φ.symm ⟨k, ⟨0, hn_pos k⟩⟩).1
  have hΦ_fst : ∀ (i : Fin m) (j : Fin (mLen i)), (Φ ⟨i, j⟩).1 = σ_to i := by
    intro i j
    have hw₁ := (hΦ_eq ⟨i, j⟩).1
    have hw₂ := (hΦ_eq ⟨i, ⟨0, hm_pos i⟩⟩).1
    refine (hw (Φ ⟨i, j⟩).1 (Φ ⟨i, j⟩).2 (Φ ⟨i, ⟨0, hm_pos i⟩⟩).1
      (Φ ⟨i, ⟨0, hm_pos i⟩⟩).2).mp ?_
    rw [hw₁, hw₂]
    exact (hy i j i ⟨0, hm_pos i⟩).mpr rfl
  have hσ_left : ∀ i : Fin m, σ_inv (σ_to i) = i := by
    intro i
    let q₀ : Q := ⟨σ_to i, ⟨0, hn_pos (σ_to i)⟩⟩
    let p₀ : P := Φ.symm q₀
    have hqp : Φ p₀ = q₀ := Φ.apply_symm_apply q₀
    have hw₁ : wP q₀.1 q₀.2 = yP p₀.1 p₀.2 := by rw [← hqp]; exact (hΦ_eq p₀).1
    have hw₂ : wP (Φ ⟨i, ⟨0, hm_pos i⟩⟩).1 (Φ ⟨i, ⟨0, hm_pos i⟩⟩).2 =
        yP i ⟨0, hm_pos i⟩ := (hΦ_eq ⟨i, ⟨0, hm_pos i⟩⟩).1
    refine (hy p₀.1 p₀.2 i ⟨0, hm_pos i⟩).mp ?_
    rw [← hw₁, ← hw₂]
    exact (hw q₀.1 q₀.2 (σ_to i) _).mpr rfl
  have hσ_right : ∀ k : Fin n, σ_to (σ_inv k) = k := by
    intro k
    let p₀ : P := Φ.symm ⟨k, ⟨0, hn_pos k⟩⟩
    have hp₀ : Φ p₀ = ⟨k, ⟨0, hn_pos k⟩⟩ := Φ.apply_symm_apply _
    have hfst := hΦ_fst p₀.1 p₀.2
    change (Φ p₀).1 = σ_to p₀.1 at hfst
    rw [hp₀] at hfst
    exact hfst.symm
  let σ : Fin m ≃ Fin n := ⟨σ_to, σ_inv, hσ_left, hσ_right⟩
  have hmn : m = n := by
    have hcard := Fintype.card_congr σ
    simpa only [Fintype.card_fin] using hcard
  have hΦ_fst_σ : ∀ (i : Fin m) (j : Fin (mLen i)), (Φ ⟨i, j⟩).1 = σ i := hΦ_fst
  have hfst_inv : ∀ (i : Fin m) (l : Fin (nLen (σ i))), (Φ.symm ⟨σ i, l⟩).1 = i := by
    intro i l
    let p' := Φ.symm ⟨σ i, l⟩
    have hp' : Φ p' = ⟨σ i, l⟩ := Φ.apply_symm_apply _
    have hf : (Φ p').1 = σ p'.1 := hΦ_fst_σ p'.1 p'.2
    rw [hp'] at hf
    exact σ.injective hf.symm
  have hcast_eq : ∀ {α : Type} {f : α → ℕ} (s : Σ a : α, Fin (f a)) {a₀ : α} (ha : s.1 = a₀),
      (⟨a₀, Fin.cast (congrArg f ha) s.2⟩ : Σ a : α, Fin (f a)) = s := by
    rintro α f ⟨a, l⟩ a₀ ha; dsimp only at ha ⊢; subst ha; rfl
  have hQ_cast : ∀ (i : Fin m) (j : Fin (mLen i)),
      (⟨σ i, Fin.cast (congrArg nLen (hΦ_fst_σ i j)) (Φ ⟨i, j⟩).2⟩ : Q) = Φ ⟨i, j⟩ :=
    fun i j ↦ hcast_eq (Φ ⟨i, j⟩) (hΦ_fst_σ i j)
  have hP_cast : ∀ (i : Fin m) (l : Fin (nLen (σ i))),
      (⟨i, Fin.cast (congrArg mLen (hfst_inv i l)) (Φ.symm ⟨σ i, l⟩).2⟩ : P) =
        Φ.symm ⟨σ i, l⟩ :=
    fun i l ↦ hcast_eq (Φ.symm ⟨σ i, l⟩) (hfst_inv i l)
  let τ : ∀ i : Fin m, Fin (mLen i) ≃ Fin (nLen (σ i)) := fun i ↦
    { toFun := fun j ↦ Fin.cast (congrArg nLen (hΦ_fst_σ i j)) (Φ ⟨i, j⟩).2
      invFun := fun l ↦ Fin.cast (congrArg mLen (hfst_inv i l)) (Φ.symm ⟨σ i, l⟩).2
      left_inv := fun j ↦ by
        have hpair : Φ.symm ⟨σ i, Fin.cast (congrArg nLen (hΦ_fst_σ i j)) (Φ ⟨i, j⟩).2⟩ = ⟨i, j⟩ :=
          by rw [hQ_cast, Φ.symm_apply_apply]
        apply Fin.ext; simp only [Fin.val_cast]
        exact congrArg (fun p : P ↦ (p.2 : ℕ)) hpair
      right_inv := fun l ↦ by
        have hq_pair :
            Φ ⟨i, Fin.cast (congrArg mLen (hfst_inv i l)) (Φ.symm ⟨σ i, l⟩).2⟩ = ⟨σ i, l⟩ :=
          by rw [hP_cast, Φ.apply_symm_apply]
        apply Fin.ext; simp only [Fin.val_cast]
        exact congrArg (fun q : Q ↦ (q.2 : ℕ)) hq_pair }
  have hmLen_eq : ∀ i : Fin m, mLen i = nLen (σ i) := fun i ↦ by
    have hc := Fintype.card_congr (τ i)
    simpa only [Fintype.card_fin] using hc
  refine ⟨hmn, ⟨σ, τ, hmLen_eq, fun i j ↦ ?_⟩, ?_⟩
  · have hq : (⟨σ i, τ i j⟩ : Q) = Φ ⟨i, j⟩ := hQ_cast i j
    have heq_p := hΦ_eq ⟨i, j⟩
    have hcf_p := hΦ_coeff ⟨i, j⟩
    rcases hΦ : Φ ⟨i, j⟩ with ⟨k', l'⟩
    rw [hΦ] at hq heq_p hcf_p
    obtain ⟨rfl, hl⟩ := Sigma.mk.inj hq
    obtain rfl := eq_of_heq hl
    exact ⟨heq_p.1, heq_p.2, hcf_p⟩
  · rw [hx_sigma, ← Equiv.sum_comp Φ (fun q ↦ d q.1 q.2 • cohnMonomial K (negIdx q)),
      ← Finset.sum_add_distrib, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsw : negIdx (Φ ⟨i, j⟩) = (posIdx ⟨i, j⟩).swap := by
      simpa only [GhostMonomialIndex.swap_swap] using
        congrArg GhostMonomialIndex.swap (hΦ_idx ⟨i, j⟩)
    rw [hΦ_coeff ⟨i, j⟩, hsw, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    congr 1
    dsimp only [posIdx]
    rw [hswap_mk, cohnMonomial_def, cohnPath_comp, cohnMonomial_def,
      cohnGhostPath_comp, ← mul_assoc]

end CohnSkewLemmas

/-! ### 2. Characterization of $\mathbf{K}_{\mathcal{L}} \cap [\mathcal{L}, \mathcal{L}]$ and
counterexamples -/

section Theorem36

private theorem list_sum_fiber_partition {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (classes : List β) (hnd : classes.Nodup) (π : α → β) (g : α → M)
    (L : List α) (hmem : ∀ a ∈ L, π a ∈ classes) :
    (L.map g).sum =
      ∑ i : Fin classes.length,
        (((L.filter (fun a ↦ decide (π a = classes[i]))).map g).sum) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : π a ∈ classes := hmem a (List.mem_cons_self)
    have htl : ∀ x ∈ tl, π x ∈ classes := fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.sum_cons, ih htl]
    have hstep : ∀ i : Fin classes.length,
        (((a :: tl).filter (fun x ↦ decide (π x = classes[i]))).map g).sum =
          (if π a = classes[i] then g a else 0) +
            ((tl.filter (fun x ↦ decide (π x = classes[i]))).map g).sum := by
      intro i
      by_cases h : π a = classes[i]
      · rw [List.filter_cons_of_pos (p := fun x ↦ decide (π x = classes[i])) (decide_eq_true h),
          List.map_cons, List.sum_cons, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      · rw [List.filter_cons_of_neg (p := fun x ↦ decide (π x = classes[i]))
            (fun hd ↦ h (of_decide_eq_true hd)),
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), zero_add]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp ha
    let i₀ : Fin classes.length := ⟨idx, hlt⟩
    rw [Finset.sum_eq_single i₀]
    · exact (ite_eq_left_iff.mpr fun hn ↦ absurd hget.symm hn).symm
    · intro i _ hi
      refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hi
      exact (hnd.getElem_inj_iff).mp (heq.symm.trans hget.symm)
    · intro hn; exact absurd (Finset.mem_univ i₀) hn

variable (K : Type w) {E : Type u} [Field K] [Quiver.{v} E]

private abbrev IncompItem (E : Type u) [Quiver.{v} E] (K : Type w) : Type (max u v w) :=
  K × (Σ w : E, {pq : TotalPathTo w × TotalPathTo w //
    ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨pq.2.1, w, pq.2.2⟩ ⟨pq.1.1, w, pq.1.2⟩ ∧
    ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨pq.1.1, w, pq.1.2⟩ ⟨pq.2.1, w, pq.2.2⟩})

private abbrev LoopSkewItem (E : Type u) [Quiver.{v} E] (K : Type w) : Type (max u v w) :=
  K × (Σ y : PosClPath E, TotalPathTo y.1.1)

private noncomputable def evalIncompItem (it : IncompItem E K) : LeavittPathAlgebra K E :=
  it.1 • (leavittPath K it.2.2.1.1.2 * leavittGhostPath K it.2.2.1.2.2 -
    leavittPath K it.2.2.1.2.2 * leavittGhostPath K it.2.2.1.1.2)

private noncomputable def evalLoopSkewItem (it : LoopSkewItem E K) : LeavittPathAlgebra K E :=
  it.1 • (leavittPath K it.2.2.2 * leavittGhostPath K it.2.1.1.2 * leavittGhostPath K it.2.2.2 -
    leavittPath K it.2.2.2 * leavittPath K it.2.1.1.2 * leavittGhostPath K it.2.2.2)

private theorem forall_ne_comp_of_not_isPrefix {w : E} {t q : TotalPathTo w}
    (h₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨q.1, w, q.2⟩ ⟨t.1, w, t.2⟩)
    (h₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨t.1, w, t.2⟩ ⟨q.1, w, q.2⟩)
    (u : Path w w) :
    (⟨q.1, w, q.2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨t.1, w, t.2.comp u⟩ ∧
    (⟨t.1, w, t.2⟩ : TauCeti.Quiver.TotalPath E) ≠ ⟨q.1, w, q.2.comp u⟩ := by
  refine ⟨fun heq ↦ h₂ ?_, fun heq ↦ h₁ ?_⟩
  · refine TauCeti.Quiver.TotalPath.isPrefix_iff.mpr ⟨⟨w, w, u⟩, ?_⟩
    rw [TauCeti.Quiver.TotalPath.mul?_mk, heq]
  · refine TauCeti.Quiver.TotalPath.isPrefix_iff.mpr ⟨⟨w, w, u⟩, ?_⟩
    rw [TauCeti.Quiver.TotalPath.mul?_mk, heq]

private theorem exists_incomp_loopSkew_of_mem_span_skewDiff {x : LeavittPathAlgebra K E}
    (hx : x ∈ Submodule.span K (leavittSkewDiffSet K (E := E))) :
    ∃ (LI : List (IncompItem E K)) (LC : List (LoopSkewItem E K)),
      x = (LI.map (evalIncompItem K)).sum + (LC.map (evalLoopSkewItem K)).sum := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, γ, μ, hgm, rfl⟩
    rcases totalPathTo_trichotomy γ μ with rfl | ⟨h, y, hy, hγ⟩ | ⟨h, z, hz, hμ⟩ | ⟨h₁, h₂⟩
    · exact absurd rfl hgm
    · rcases γ with ⟨u₁, γ⟩; rcases μ with ⟨u₂, μ⟩
      dsimp only at h hγ; subst h; subst hγ
      refine ⟨[], [(-1, ⟨⟨⟨w, y⟩, hy⟩, ⟨u₁, μ⟩⟩)], ?_⟩
      simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_singleton,
        evalLoopSkewItem, neg_one_smul, neg_sub]
      rw [← leavittPath_comp, mul_assoc (leavittPath K μ), ← leavittGhostPath_comp]
    · rcases γ with ⟨u₁, γ⟩; rcases μ with ⟨u₂, μ⟩
      dsimp only at h hμ; subst h; subst hμ
      refine ⟨[], [(1, ⟨⟨⟨w, z⟩, hz⟩, ⟨u₂, γ⟩⟩)], ?_⟩
      simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_singleton,
        evalLoopSkewItem, one_smul]
      rw [← leavittPath_comp, mul_assoc (leavittPath K γ), ← leavittGhostPath_comp]
    · refine ⟨[(1, ⟨w, ⟨(γ, μ), ⟨h₂, h₁⟩⟩⟩)], [], ?_⟩
      simp [evalIncompItem]
  · exact ⟨[], [], by simp⟩
  · rintro a b _ _ ⟨LI₁, LC₁, rfl⟩ ⟨LI₂, LC₂, rfl⟩
    refine ⟨LI₁ ++ LI₂, LC₁ ++ LC₂, ?_⟩
    simp only [List.map_append, List.sum_append]; abel
  · rintro r a _ ⟨LI, LC, rfl⟩
    refine ⟨LI.map (fun it ↦ (r * it.1, it.2)), LC.map (fun it ↦ (r * it.1, it.2)), ?_⟩
    have hmapI : (LI.map (fun it ↦ (r * it.1, it.2))).map (evalIncompItem K) =
        (LI.map (evalIncompItem K)).map (r • ·) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun it _ ↦ ?_
      dsimp only [Function.comp_apply, evalIncompItem]
      exact mul_smul r it.1 _
    have hmapC : (LC.map (fun it ↦ (r * it.1, it.2))).map (evalLoopSkewItem K) =
        (LC.map (evalLoopSkewItem K)).map (r • ·) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun it _ ↦ ?_
      dsimp only [Function.comp_apply, evalLoopSkewItem]
      exact mul_smul r it.1 _
    have hsmul_sum : ∀ L : List (LeavittPathAlgebra K E),
        (L.map (r • ·)).sum = r • L.sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons hd tl ih => rw [List.map_cons, List.sum_cons, List.sum_cons, smul_add, ih]
    rw [hmapI, hmapC, hsmul_sum, hsmul_sum, smul_add]

private theorem group_loopSkew_list (LC : List (LoopSkewItem E K)) :
    ∃ (m : ℕ) (mLen : Fin m → ℕ) (c : ∀ i : Fin m, Fin (mLen i) → K)
      (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
      (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
      (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
      (LC.map (evalLoopSkewItem K)).sum =
        ∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2) := by
  classical
  let π : LoopSkewItem E K → PosClPathClass E := fun it ↦ Quotient.mk (posClPathSetoid E) it.2.1
  let classes := (LC.map π).dedup
  have hnd : classes.Nodup := List.nodup_dedup _
  have hmem : ∀ it ∈ LC, π it ∈ classes := fun it hit ↦
    List.mem_dedup.mpr (List.mem_map_of_mem hit)
  let block : Fin classes.length → List (LoopSkewItem E K) := fun i ↦
    LC.filter (fun it ↦ decide (π it = classes[i]))
  let mLen : Fin classes.length → ℕ := fun i ↦ (block i).length
  refine ⟨classes.length, mLen, fun i j ↦ ((block i)[j]).1,
    fun i j ↦ ((block i)[j]).2.1, fun i j ↦ ((block i)[j]).2.2, ?_, ?_⟩
  · intro i j i' j'
    have h₁ : π ((block i)[j]) = classes[i] := by
      have hm := List.getElem_mem j.isLt
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have h₂ : π ((block i')[j']) = classes[i'] := by
      have hm := List.getElem_mem j'.isLt
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    constructor
    · intro hcl
      have hq : π ((block i)[j]) = π ((block i')[j']) := Quotient.sound hcl
      rw [h₁, h₂] at hq
      exact Fin.ext (hnd.getElem_inj_iff.mp hq)
    · rintro rfl
      exact Quotient.exact (h₁.trans h₂.symm)
  · rw [list_sum_fiber_partition classes hnd π (evalLoopSkewItem K) LC hmem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact list_sum_get (block i) (evalLoopSkewItem K)

/-- Literal decomposition of $\mathbf{K}_{L_K(E)}$ when `(2 : K) ≠ 0`: an element `x` is
skew-symmetric if and only if it is a sum of prefix-incomparable skew pairs
$b_i (t_i q_i^* - q_i t_i^*)$ and conjugated closed-path skew pairs
$c_{ij} (x_{ij} y_{ij}^* x_{ij}^* - x_{ij} y_{ij} x_{ij}^*)$ grouped by cyclic equivalence. -/
theorem mem_skewSubmodule_leavitt_iff_ne_two (h2 : (2 : K) ≠ 0) (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ↔
      ∃ (l m : ℕ) (mLen : Fin m → ℕ) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        x =
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) := by
  constructor
  · intro hx
    rw [skewSubmodule_leavitt_eq_span_ne_two K h2] at hx
    obtain ⟨LI, LC, rfl⟩ := exists_incomp_loopSkew_of_mem_span_skewDiff K hx
    obtain ⟨m, mLen, c, yP, xP, hy, hLC⟩ := group_loopSkew_list K LC
    refine ⟨LI.length, m, mLen, fun i ↦ (LI[i]).1, c,
      fun i ↦ (LI[i]).2.1, fun i ↦ (LI[i]).2.2.1.1, fun i ↦ (LI[i]).2.2.1.2, yP, xP,
      fun i u ↦ forall_ne_comp_of_not_isPrefix (LI[i]).2.2.2.1 (LI[i]).2.2.2.2 u, hy, ?_⟩
    rw [list_sum_get LI (evalIncompItem K), hLC]
    rfl
  · rintro ⟨l, m, mLen, b, c, wt, t, q, yP, xP, -, -, rfl⟩
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
    · rw [mem_skewSubmodule_iff, star_sub, star_leavittPath_mul_leavittGhostPath,
        star_leavittPath_mul_leavittGhostPath, neg_sub]
    · rw [mem_skewSubmodule_iff, star_sub]
      have hst : star (leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
          leavittGhostPath K (xP i j).2) =
          leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 := by
        rw [star_mul, star_mul, star_leavittGhostPath, star_leavittPath, star_leavittPath,
          mul_assoc]
      have hst' : star (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
          leavittGhostPath K (xP i j).2) =
          leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 := by
        rw [← hst, star_star]
      rw [hst, hst', neg_sub]

/-- Over any field `K` with `(2 : K) = 0` and any vertex `v : E` with
`epsilonVecR K v ∉ bSpanSubmodule K E`, the vertex idempotent `leavittVertex K v` lies in
$\mathbf{K}_{L_K(E)}$, yet cannot be written as a sum of diagonal terms satisfying
$\sum a_i \varepsilon_{r(p_i)} \in \mathrm{span}_K \{B_u\}$, prefix-incomparable skew pairs, and
cyclic-class-grouped closed-path skew pairs. -/
theorem leavittVertex_mem_skew_and_not_exists_balanced_decomp_of_notMem_bSpan
    (h2 : (2 : K) = 0) {v : E} (hv : epsilonVecR K v ∉ bSpanSubmodule K E) :
    leavittVertex K v ∈
      skewSubmodule K (A := LeavittPathAlgebra K E) ∧
    ¬ ∃ (k l m : ℕ) (mLen : Fin m → ℕ) (a : Fin k → K) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (p : Fin k → TauCeti.Quiver.TotalPath E)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        leavittVertex K v =
          (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) := by
  refine ⟨?_, ?_⟩
  · rw [mem_skewSubmodule_iff, star_leavittVertex]
    have h0 : (2 : K) • leavittVertex K v = 0 := by rw [h2, zero_smul]
    rw [two_smul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · rintro ⟨k, l, m, mLen, a, b, c, p, wt, t, q, yP, xP, ha_mem, hinc, -, heq⟩
    have htr := congrArg (fun z ↦ (leavittTraceMap K E z).1) heq
    have hL : (leavittTraceMap K E (leavittVertex K v)).1 =
        Submodule.Quotient.mk (epsilonVecR K v) := by
      have hmon : cohnToLeavitt K E
          (cohnMonomial K ⟨v, ⟨v, Path.nil⟩, ⟨v, Path.nil⟩⟩) =
          leavittVertex K v := by
        rw [cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath,
          leavittPath_nil, leavittGhostPath_nil, leavittVertex_mul_self]
      rw [← hmon, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial, monomialTraceRaw_diag,
        rawToTraceCodomain_apply]
    have hR1 : (leavittTraceMap K E
        (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2))).1 = 0 := by
      rw [map_sum, Prod.fst_sum]
      have hterm : ∀ i : Fin k,
          (leavittTraceMap K E
            (a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2))).1 =
            (bSpanSubmodule K E).mkQ (a i • epsilonVecR K (p i).2.1) := fun i ↦ by
        rcases p i with ⟨u, w₀, pi⟩
        rw [map_smul, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
          ← cohnMonomial_def K w₀ ⟨u, pi⟩ ⟨u, pi⟩, leavittTraceMap_cohnToLeavitt,
          cohnTraceMap_cohnMonomial, monomialTraceRaw_diag, rawToTraceCodomain_apply]
        simp
      simp_rw [hterm, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ha_mem
    have hR2 : (leavittTraceMap K E
        (∑ i : Fin l, b i •
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
            leavittPath K (q i).2 * leavittGhostPath K (t i).2))).1 = 0 := by
      rw [map_sum, Prod.fst_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hn₁ := not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).2)
      have hn₂ := not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).1)
      have hqt : leavittTraceMap K E
          (leavittPath K (q i).2 * leavittGhostPath K (t i).2) = 0 := by
        rw [← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul, ← cohnMonomial_def,
          leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
          monomialTraceRaw_of_incomparable K (q i) (t i) hn₁ hn₂, map_zero]
      have htq : leavittTraceMap K E
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2) = 0 := by
        rw [← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul, ← cohnMonomial_def,
          leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
          monomialTraceRaw_of_incomparable K (t i) (q i) hn₂ hn₁, map_zero]
      rw [map_smul, map_sub, htq, hqt, sub_zero, smul_zero, Prod.fst_zero]
    have hR3 : (leavittTraceMap K E
        (∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2))).1 = 0 := by
      simp_rw [map_sum, map_smul, map_sub, leavittTraceMap_conj_neg, leavittTraceMap_conj_pos]
      simp [Prod.fst_sum]
    rw [map_add, map_add, Prod.fst_add, Prod.fst_add, hL, hR1, hR2, hR3, add_zero, add_zero,
      Submodule.Quotient.mk_eq_zero] at htr
    exact hv htr

/-- On the finite acyclic quiver $a \to v \to b$ over any field `K` with `(2 : K) = 0`,
`leavittVertex K ThreePathVertex.b` belongs to $\mathbf{K}_{L_K(E)}$, yet admits no decomposition
whose diagonal part satisfies $\sum a_i \varepsilon_{r(p_i)} \in \mathrm{span}_K \{B_u\}$. -/
theorem leavittVertex_mem_skew_and_not_exists_balanced_decomp_threePath (h2 : (2 : K) = 0) :
    leavittVertex K ThreePathVertex.b ∈
      skewSubmodule K (A := LeavittPathAlgebra K ThreePathVertex) ∧
    ¬ ∃ (k l m : ℕ) (mLen : Fin m → ℕ) (a : Fin k → K) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (p : Fin k → TauCeti.Quiver.TotalPath ThreePathVertex)
        (wt : Fin l → ThreePathVertex) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath ThreePathVertex)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K ThreePathVertex) ∧
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath ThreePathVertex) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath ThreePathVertex) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        leavittVertex K ThreePathVertex.b =
          (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) := by
  refine leavittVertex_mem_skew_and_not_exists_balanced_decomp_of_notMem_bSpan K h2 fun htr ↦ ?_
  let φ : (ThreePathVertex →₀ K) →ₗ[K] K :=
    { toFun := fun z ↦ z .a + z .v + z .b
      map_add' := fun z₁ z₂ ↦ by simp; abel
      map_smul' := fun r z ↦ by simp [mul_add] }
  have hφ_apply : ∀ z : ThreePathVertex →₀ K, φ z = z .a + z .v + z .b := fun _ ↦ rfl
  have hker : ∀ z ∈ bSpanSubmodule K ThreePathVertex, φ z = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨w, rfl⟩
      cases w with
      | a =>
        have hsub : Subsingleton (Star ThreePathVertex.a) :=
          ⟨fun ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ ↦ by cases g₁; cases g₂; rfl⟩
        have hra : IsRegularVertex ThreePathVertex.a :=
          ⟨⟨⟨.v, .e⟩⟩, @Finite.of_subsingleton _ hsub⟩
        let _ : Fintype (Star ThreePathVertex.a) := @Fintype.ofSubsingleton _ ⟨.v, .e⟩ hsub
        rw [bVecR_of_isRegularVertex K ThreePathVertex.a hra]
        have huniv : (Finset.univ : Finset (Star ThreePathVertex.a)) = {⟨.v, .e⟩} := by
          ext s; simp [hsub.elim s ⟨.v, .e⟩]
        rw [huniv, Finset.sum_singleton, map_sub, hφ_apply, hφ_apply]
        simp [epsilonVecR_def]
      | v =>
        have hsub : Subsingleton (Star ThreePathVertex.v) :=
          ⟨fun ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ ↦ by cases g₁; cases g₂; rfl⟩
        let _ : Fintype (Star ThreePathVertex.v) := @Fintype.ofSubsingleton _ ⟨.b, .f⟩ hsub
        rw [bVecR_of_isRegularVertex K ThreePathVertex.v isRegularVertex_threePath_v]
        have huniv : (Finset.univ : Finset (Star ThreePathVertex.v)) = {⟨.b, .f⟩} := by
          ext s; simp [hsub.elim s ⟨.b, .f⟩]
        rw [huniv, Finset.sum_singleton, map_sub, hφ_apply, hφ_apply]
        simp [epsilonVecR_def]
      | b =>
        have hnr : ¬ IsRegularVertex ThreePathVertex.b := by
          rintro ⟨⟨⟨u, g⟩⟩, -⟩; cases g
        rw [bVecR_of_not_isRegularVertex K ThreePathVertex.b hnr, map_zero]
    · exact map_zero φ
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [map_smul, hx, smul_zero]
  have hev := hker _ htr
  rw [hφ_apply] at hev
  simp [epsilonVecR_def] at hev

/-- On any graph `E` containing a positive-length closed path `c : Path v v`, the element
`c* - c = v c* v* - v c v*` is a single conjugated closed-path skew difference (`m = 1, m_1 = 1,
c_{1,1} = 1`), yet does not belong to `[L_K(E), L_K(E)]`, showing that the zero-sum condition
$\sum_{j=1}^{m_i} c_{ij} = 0$ is indispensable in characterizing
$\mathbf{K}_{\mathcal{L}} \cap [\mathcal{L}, \mathcal{L}]$. -/
theorem leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top
    {v : E} (c : Path v v) (hc : 0 < c.length) :
    leavittGhostPath K c - leavittPath K c ∈
      skewSubmodule K (A := LeavittPathAlgebra K E) ∧
    leavittGhostPath K c - leavittPath K c =
      (1 : K) • (leavittPath K (Path.nil : Path v v) * leavittGhostPath K c *
        leavittGhostPath K (Path.nil : Path v v) -
        leavittPath K (Path.nil : Path v v) * leavittPath K c *
          leavittGhostPath K (Path.nil : Path v v)) ∧
    leavittGhostPath K c - leavittPath K c ∉
      lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) := by
  have hvp : leavittVertex K v * leavittPath K c * leavittVertex K v = leavittPath K c := by
    rw [← cohnToLeavitt_cohnVertex, ← cohnToLeavitt_cohnPath, ← map_mul, ← map_mul,
      cohnVertex_mul_cohnPath, cohnPath_mul_cohnVertex]
  have hvg : leavittVertex K v * leavittGhostPath K c * leavittVertex K v =
      leavittGhostPath K c := by
    rw [← cohnToLeavitt_cohnVertex, ← cohnToLeavitt_cohnGhostPath, ← map_mul, ← map_mul,
      cohnVertex_mul_cohnGhostPath, cohnGhostPath_mul_cohnVertex]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_skewSubmodule_iff, star_sub, star_leavittGhostPath, star_leavittPath, neg_sub]
  · rw [one_smul, leavittPath_nil, leavittGhostPath_nil, hvg, hvp]
  · rw [lieBracketSubmodule_top_eq_commutatorSubmodule,
      ← ker_leavittTraceMap_eq_commutatorSubmodule K E, LinearMap.mem_ker]
    intro h0
    have hp := leavittTraceMap_conj_pos K ⟨⟨v, c⟩, hc⟩ ⟨v, Path.nil⟩
    have hg := leavittTraceMap_conj_neg K ⟨⟨v, c⟩, hc⟩ ⟨v, Path.nil⟩
    dsimp only at hp hg
    rw [leavittPath_nil, leavittGhostPath_nil, hvp] at hp
    rw [leavittPath_nil, leavittGhostPath_nil, hvg] at hg
    rw [map_sub, hg, hp] at h0
    have hev := DFunLike.congr_fun (congrArg (fun p ↦ p.2.2) h0)
      (Quotient.mk (posClPathSetoid E) ⟨⟨v, c⟩, hc⟩)
    simp at hev

/-- **Repaired characterization of $\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)]$ when
`(2 : K) ≠ 0`**: `x` is both skew-symmetric and a sum of commutators if and only if `x` is a sum
of prefix-incomparable skew pairs $b_i (t_i q_i^* - q_i t_i^*)$ and cyclic-class-grouped
conjugated closed-path skew pairs $c_{ij} (x_{ij} y_{ij}^* x_{ij}^* - x_{ij} y_{ij} x_{ij}^*)$
whose coefficients satisfy $\sum_{j=1}^{m_i} c_{ij} = 0$ for every block `i`. -/
theorem mem_skew_inter_lieBracket_top_iff_ne_two (h2 : (2 : K) ≠ 0) (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      ∃ (l m : ℕ) (mLen : Fin m → ℕ) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) ∧
        x =
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) := by
  rw [Submodule.mem_inf, lieBracketSubmodule_top_eq_commutatorSubmodule,
    ← ker_leavittTraceMap_eq_commutatorSubmodule K E, LinearMap.mem_ker]
  have htr_form : ∀ (l m : ℕ) (mLen : Fin m → ℕ) (b : Fin l → K)
      (c : ∀ i : Fin m, Fin (mLen i) → K)
      (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
      (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
      (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
      (∀ (i : Fin l) (u : Path (wt i) (wt i)),
        (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
          ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
        (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
          ⟨(q i).1, wt i, (q i).2.comp u⟩) →
      (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') →
      (leavittTraceMap K E
        ((∑ i : Fin l, b i •
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
            leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
        (∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2))) = 0 ↔
        ∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) := by
    intro l m mLen b c wt t q yP xP hinc hy
    have hI : leavittTraceMap K E
        (∑ i : Fin l, b i •
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
            leavittPath K (q i).2 * leavittGhostPath K (t i).2)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hn₁ := not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).2)
      have hn₂ := not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).1)
      rw [map_smul, map_sub, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
        ← cohnMonomial_def, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
        monomialTraceRaw_of_incomparable K (t i) (q i) hn₂ hn₁, map_zero,
        ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul, ← cohnMonomial_def,
        leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
        monomialTraceRaw_of_incomparable K (q i) (t i) hn₁ hn₂, map_zero, sub_zero, smul_zero]
    have hC : leavittTraceMap K E
        (∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2)) =
        (0, -∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (yP i j)) (1 : K),
          ∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (yP i j)) (1 : K)) := by
      simp_rw [map_sum, map_smul, map_sub, leavittTraceMap_conj_neg, leavittTraceMap_conj_pos]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]
    rw [map_add, hI, zero_add, hC, Prod.ext_iff, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, true_and, neg_eq_zero, and_self,
      fin_block_sum_single_eq_zero_iff K c yP hy]
  constructor
  · rintro ⟨hx_skew, hx_tr⟩
    obtain ⟨l, m, mLen, b, c, wt, t, q, yP, xP, hinc, hy, rfl⟩ :=
      (mem_skewSubmodule_leavitt_iff_ne_two K h2 x).mp hx_skew
    exact ⟨l, m, mLen, b, c, wt, t, q, yP, xP, hinc, hy,
      (htr_form l m mLen b c wt t q yP xP hinc hy).mp hx_tr, rfl⟩
  · rintro ⟨l, m, mLen, b, c, wt, t, q, yP, xP, hinc, hy, hc0, rfl⟩
    exact ⟨(mem_skewSubmodule_leavitt_iff_ne_two K h2 _).mpr
      ⟨l, m, mLen, b, c, wt, t, q, yP, xP, hinc, hy, rfl⟩,
      (htr_form l m mLen b c wt t q yP xP hinc hy).mpr hc0⟩

/-- Characterization of $\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)]$ when `ringChar K ≠ 2`. -/
theorem mem_skew_inter_lieBracket_top_iff_of_ringChar_ne_two (hchar : ringChar K ≠ 2)
    (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      ∃ (l m : ℕ) (mLen : Fin m → ℕ) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) ∧
        x =
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) :=
  mem_skew_inter_lieBracket_top_iff_ne_two K
    (fun h2 ↦ hchar (ringChar.eq_iff.mpr (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2))) x

private theorem exists_diag_add_skewDiff_of_mem_span_two (h2 : (2 : K) = 0)
    {x : LeavittPathAlgebra K E} (hx : x ∈ Submodule.span K (leavittSkewCharTwoSet K (E := E))) :
    ∃ (LD : List (K × TauCeti.Quiver.TotalPath E)) (y : LeavittPathAlgebra K E),
      y ∈ Submodule.span K (leavittSkewDiffSet K (E := E)) ∧
      x = (LD.map (fun it ↦ it.1 • (leavittPath K it.2.2.2 * leavittGhostPath K it.2.2.2))).sum +
        y := by
  have hneg_eq_self : ∀ z : LeavittPathAlgebra K E, -z = z := fun z ↦ by
    have h0 : (2 : K) • z = 0 := by rw [h2, zero_smul]
    rw [two_smul] at h0
    exact (eq_neg_of_add_eq_zero_left h0).symm
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ (⟨w, p, rfl⟩ | ⟨w, γ, μ, hgm, rfl⟩)
    · refine ⟨[(1, ⟨p.1, w, p.2⟩)], 0, Submodule.zero_mem _, ?_⟩
      simp
    · refine ⟨[], leavittPath K γ.2 * leavittGhostPath K μ.2 -
        leavittPath K μ.2 * leavittGhostPath K γ.2, Submodule.subset_span ⟨w, γ, μ, hgm, rfl⟩, ?_⟩
      simp [sub_eq_add_neg, hneg_eq_self]
  · exact ⟨[], 0, Submodule.zero_mem _, by simp⟩
  · rintro a b _ _ ⟨LD₁, y₁, hy₁, rfl⟩ ⟨LD₂, y₂, hy₂, rfl⟩
    refine ⟨LD₁ ++ LD₂, y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, ?_⟩
    simp only [List.map_append, List.sum_append]; abel
  · rintro r a _ ⟨LD, y, hy, rfl⟩
    refine ⟨LD.map (fun it ↦ (r * it.1, it.2)), r • y, Submodule.smul_mem _ r hy, ?_⟩
    have hmap : (LD.map (fun it ↦ (r * it.1, it.2))).map
          (fun it ↦ it.1 • (leavittPath K it.2.2.2 * leavittGhostPath K it.2.2.2)) =
        (LD.map (fun it ↦ it.1 • (leavittPath K it.2.2.2 * leavittGhostPath K it.2.2.2))).map
          (r • ·) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun it _ ↦ ?_
      dsimp only [Function.comp_apply]
      exact mul_smul r it.1 _
    have hsmul_sum : ∀ L : List (LeavittPathAlgebra K E), (L.map (r • ·)).sum = r • L.sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih => rw [List.map_cons, List.sum_cons, List.sum_cons, smul_add, ih]
    rw [hmap, hsmul_sum, smul_add]

/-- **Repaired characterization of $\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)]$ when
`(2 : K) = 0`**: `x` is both skew-symmetric and a sum of commutators if and only if `x` is a sum
of diagonal terms $a_i p_i p_i^*$ with $\sum a_i \varepsilon_{r(p_i)} \in \mathrm{span}_K \{B_v\}$,
prefix-incomparable skew pairs $b_i (t_i q_i^* - q_i t_i^*)$, and cyclic-class-grouped conjugated
closed-path skew pairs $c_{ij} (x_{ij} y_{ij}^* x_{ij}^* - x_{ij} y_{ij} x_{ij}^*)$ with
$\sum_{j=1}^{m_i} c_{ij} = 0$ for every block `i`. -/
theorem mem_skew_inter_lieBracket_top_iff_two (h2 : (2 : K) = 0) (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      ∃ (k l m : ℕ) (mLen : Fin m → ℕ) (a : Fin k → K) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (p : Fin k → TauCeti.Quiver.TotalPath E)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) ∧
        x =
          (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) := by
  rw [Submodule.mem_inf, lieBracketSubmodule_top_eq_commutatorSubmodule,
    ← ker_leavittTraceMap_eq_commutatorSubmodule K E, LinearMap.mem_ker]
  have htr_form : ∀ (k l m : ℕ) (mLen : Fin m → ℕ) (a : Fin k → K) (b : Fin l → K)
      (c : ∀ i : Fin m, Fin (mLen i) → K)
      (p : Fin k → TauCeti.Quiver.TotalPath E)
      (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
      (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
      (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
      (∀ (i : Fin l) (u : Path (wt i) (wt i)),
        (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
          ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
        (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
          ⟨(q i).1, wt i, (q i).2.comp u⟩) →
      (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') →
      (leavittTraceMap K E
        ((∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
        (∑ i : Fin l, b i •
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
            leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
        (∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2))) = 0 ↔
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
        (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0)) := by
    intro k l m mLen a b c p wt t q yP xP hinc hy
    have hD : leavittTraceMap K E
        (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) =
        (Submodule.Quotient.mk (∑ i : Fin k, a i • epsilonVecR K (p i).2.1), 0, 0) := by
      rw [map_sum]
      have hterm : ∀ i : Fin k,
          leavittTraceMap K E (a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) =
            ((bSpanSubmodule K E).mkQ (a i • epsilonVecR K (p i).2.1), 0, 0) := fun i ↦ by
        rcases p i with ⟨u, w₀, pi⟩
        rw [map_smul, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
          ← cohnMonomial_def K w₀ ⟨u, pi⟩ ⟨u, pi⟩, leavittTraceMap_cohnToLeavitt,
          cohnTraceMap_cohnMonomial, monomialTraceRaw_diag, rawToTraceCodomain_apply]
        ext <;> simp
      simp_rw [hterm]
      ext
      · simp only [Prod.fst_sum]; rw [← map_sum, Submodule.mkQ_apply]
      · simp [Prod.snd_sum]
      · simp [Prod.snd_sum]
    have hI : leavittTraceMap K E
        (∑ i : Fin l, b i •
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
            leavittPath K (q i).2 * leavittGhostPath K (t i).2)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hn₁ := not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).2)
      have hn₂ := not_isPrefix_of_forall_ne_comp (fun u ↦ (hinc i u).1)
      rw [map_smul, map_sub, ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul,
        ← cohnMonomial_def, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
        monomialTraceRaw_of_incomparable K (t i) (q i) hn₂ hn₁, map_zero,
        ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnGhostPath, ← map_mul, ← cohnMonomial_def,
        leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial,
        monomialTraceRaw_of_incomparable K (q i) (t i) hn₁ hn₂, map_zero, sub_zero, smul_zero]
    have hC : leavittTraceMap K E
        (∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2)) =
        (0, -∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (yP i j)) (1 : K),
          ∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • Finsupp.single (Quotient.mk (posClPathSetoid E) (yP i j)) (1 : K)) := by
      simp_rw [map_sum, map_smul, map_sub, leavittTraceMap_conj_neg, leavittTraceMap_conj_pos]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]
    rw [map_add, map_add, hD, hI, add_zero, hC, Prod.ext_iff, Prod.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero,
      Submodule.Quotient.mk_eq_zero, neg_eq_zero, and_self,
      fin_block_sum_single_eq_zero_iff K c yP hy]
  constructor
  · rintro ⟨hx_skew, hx_tr⟩
    rw [skewSubmodule_leavitt_eq_span_two K h2] at hx_skew
    obtain ⟨LD, y, hy_diff, rfl⟩ := exists_diag_add_skewDiff_of_mem_span_two K h2 hx_skew
    obtain ⟨LI, LC, rfl⟩ := exists_incomp_loopSkew_of_mem_span_skewDiff K hy_diff
    obtain ⟨m, mLen, c, yP, xP, hy, hLC⟩ := group_loopSkew_list K LC
    let k := LD.length
    let l := LI.length
    let a : Fin k → K := fun i ↦ (LD[i]).1
    let p : Fin k → TauCeti.Quiver.TotalPath E := fun i ↦ (LD[i]).2
    let b : Fin l → K := fun i ↦ (LI[i]).1
    let wt : Fin l → E := fun i ↦ (LI[i]).2.1
    let t : ∀ i : Fin l, TotalPathTo (wt i) := fun i ↦ (LI[i]).2.2.1.1
    let q : ∀ i : Fin l, TotalPathTo (wt i) := fun i ↦ (LI[i]).2.2.1.2
    have hinc : ∀ (i : Fin l) (u : Path (wt i) (wt i)),
        (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
          ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
        (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
          ⟨(q i).1, wt i, (q i).2.comp u⟩ :=
      fun i u ↦ forall_ne_comp_of_not_isPrefix (LI[i]).2.2.2.1 (LI[i]).2.2.2.2 u
    have hx_eq :
        (LD.map (fun it ↦ it.1 • (leavittPath K it.2.2.2 * leavittGhostPath K it.2.2.2))).sum +
          ((LI.map (evalIncompItem K)).sum + (LC.map (evalLoopSkewItem K)).sum) =
        (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
        (∑ i : Fin l, b i •
          (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
            leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
        (∑ i : Fin m, ∑ j : Fin (mLen i),
          c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 -
            leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2)) := by
      rw [list_sum_get LD _, list_sum_get LI _, hLC, add_assoc]
      rfl
    rw [hx_eq] at hx_tr
    obtain ⟨ha_mem, hc0⟩ := (htr_form k l m mLen a b c p wt t q yP xP hinc hy).mp hx_tr
    exact ⟨k, l, m, mLen, a, b, c, p, wt, t, q, yP, xP, ha_mem, hinc, hy, hc0, hx_eq⟩
  · rintro ⟨k, l, m, mLen, a, b, c, p, wt, t, q, yP, xP, ha_mem, hinc, hy, hc0, rfl⟩
    have hskew_term : ∀ z : LeavittPathAlgebra K E, star z = z →
        z ∈ skewSubmodule K (A := LeavittPathAlgebra K E) := fun z hz ↦ by
      rw [mem_skewSubmodule_iff, hz]
      have h0 : (2 : K) • z = 0 := by rw [h2, zero_smul]
      rw [two_smul] at h0
      exact eq_neg_of_add_eq_zero_left h0
    refine ⟨Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_,
      (htr_form k l m mLen a b c p wt t q yP xP hinc hy).mpr ⟨ha_mem, hc0⟩⟩
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hskew_term _ ?_)
      rw [star_leavittPath_mul_leavittGhostPath]
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [mem_skewSubmodule_iff, star_sub, star_leavittPath_mul_leavittGhostPath,
        star_leavittPath_mul_leavittGhostPath, neg_sub]
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ ?_
      rw [mem_skewSubmodule_iff, star_sub]
      have hst : star (leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
          leavittGhostPath K (xP i j).2) =
          leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 := by
        rw [star_mul, star_mul, star_leavittGhostPath, star_leavittPath, star_leavittPath,
          mul_assoc]
      have hst' : star (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
          leavittGhostPath K (xP i j).2) =
          leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2 := by
        rw [← hst, star_star]
      rw [hst, hst', neg_sub]

/-- Characterization of $\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)]$ when `ringChar K = 2`. -/
theorem mem_skew_inter_lieBracket_top_iff_of_ringChar_eq_two (hchar : ringChar K = 2)
    (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      ∃ (k l m : ℕ) (mLen : Fin m → ℕ) (a : Fin k → K) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (p : Fin k → TauCeti.Quiver.TotalPath E)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath E)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
        (∀ (i : Fin l) (u : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(t i).1, wt i, (t i).2.comp u⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath E) ≠
            ⟨(q i).1, wt i, (q i).2.comp u⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        (∀ i : Fin m, ∑ j : Fin (mLen i), c i j = 0) ∧
        x =
          (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) :=
  mem_skew_inter_lieBracket_top_iff_two K (@CharTwo.two_eq_zero K _ (ringChar.of_eq hchar)) x

end Theorem36

/-! ### 3. Acyclic specialization, cycle non-equality, and simple Leavitt path algebras -/

section CorollariesAndMainProp

variable (K : Type w) {E : Type u} [Field K] [Quiver.{v} E]

private theorem incomp_of_not_hasCycle_of_ne (hacyc : ¬ HasCycle E) {w : E}
    {t q : TotalPathTo w} (hne : t ≠ q) :
    ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨t.1, w, t.2⟩ ⟨q.1, w, q.2⟩ ∧
    ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨q.1, w, q.2⟩ ⟨t.1, w, t.2⟩ := by
  rcases totalPathTo_trichotomy t q with rfl | ⟨_, y, hy, _⟩ | ⟨_, z, hz, _⟩ | hinc
  · exact absurd rfl hne
  · exact False.elim (hacyc (hasCycle_iff_exists_length_pos.mpr ⟨w, y, hy⟩))
  · exact False.elim (hacyc (hasCycle_iff_exists_length_pos.mpr ⟨w, z, hz⟩))
  · exact hinc

/-- **Acyclic Leavitt path algebra skew-commutator equality in characteristic `≠ 2`**:
if `E` has no directed cycles and `(2 : K) ≠ 0`, then
$\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)] = \mathbf{K}_{L_K(E)}$. -/
theorem skew_inf_lieBracket_top_eq_skew_of_not_hasCycle (hacyc : ¬ HasCycle E) (h2 : (2 : K) ≠ 0) :
    skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) =
      skewSubmodule K (A := LeavittPathAlgebra K E) := by
  rw [inf_eq_left, skewSubmodule_leavitt_eq_span_ne_two K h2,
    lieBracketSubmodule_top_eq_commutatorSubmodule, Submodule.span_le]
  rintro _ ⟨w, γ, μ, hgm, rfl⟩
  obtain ⟨h₁, h₂⟩ := incomp_of_not_hasCycle_of_ne hacyc hgm
  exact Submodule.sub_mem _
    (leavittPath_mul_leavittGhostPath_mem_commutator_of_incomparable K γ μ h₁ h₂)
    (leavittPath_mul_leavittGhostPath_mem_commutator_of_incomparable K μ γ h₂ h₁)

/-- If `E` has no directed cycles and `ringChar K ≠ 2`, then
$\mathbf{K}_{L_K(E)} \cap [L_K(E), L_K(E)] = \mathbf{K}_{L_K(E)}$. -/
theorem skew_inf_lieBracket_top_eq_skew_of_not_hasCycle_of_ringChar_ne_two
    (hacyc : ¬ HasCycle E) (hchar : ringChar K ≠ 2) :
    skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) =
      skewSubmodule K (A := LeavittPathAlgebra K E) :=
  skew_inf_lieBracket_top_eq_skew_of_not_hasCycle K hacyc
    fun h2 ↦ hchar (ringChar.eq_iff.mpr (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2))

/-- **Acyclic Leavitt path algebra skew-commutator characterization in characteristic `2`**:
if `E` has no directed cycles and `(2 : K) = 0`, then `x ∈ K_L ∩ [L, L]` holds if and only if
$x = \sum_{i=1}^k a_i p_i p_i^* + \sum_{i=1}^l b_i (t_i q_i^* - q_i t_i^*)$ with
$\sum_{i=1}^k a_i \varepsilon_{r(p_i)} \in \mathrm{span}_K \{B_v\}$ and $t_i \neq q_i$. -/
theorem mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_two
    (hacyc : ¬ HasCycle E) (h2 : (2 : K) = 0) (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      ∃ (k l : ℕ) (a : Fin k → K) (b : Fin l → K)
        (p : Fin k → TauCeti.Quiver.TotalPath E)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i)),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
        (∀ i : Fin l, t i ≠ q i) ∧
        x = (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          ∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2) := by
  rw [mem_skew_inter_lieBracket_top_iff_two K h2]
  constructor
  · rintro ⟨k, l, m, mLen, a, b, c, p, wt, t, q, yP, xP, ha_mem, hinc, -, -, rfl⟩
    have hm_zero : (∑ i : Fin m, ∑ j : Fin (mLen i),
        c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
          leavittGhostPath K (xP i j).2 -
          leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
            leavittGhostPath K (xP i j).2)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      exact False.elim (hacyc (hasCycle_iff_exists_length_pos.mpr
        ⟨(yP i j).1.1, (yP i j).1.2, (yP i j).2⟩))
    refine ⟨k, l, a, b, p, wt, t, q, ha_mem, fun i heq ↦ ?_, by rw [hm_zero, add_zero]⟩
    have hnil := (hinc i Path.nil).1
    rw [heq, Path.comp_nil] at hnil
    exact hnil rfl
  · rintro ⟨k, l, a, b, p, wt, t, q, ha_mem, hne, rfl⟩
    refine ⟨k, l, 0, fun i ↦ Fin.elim0 i, a, b, fun i ↦ Fin.elim0 i, p, wt, t, q,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ha_mem,
      fun i u ↦ ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    obtain ⟨h₁, h₂⟩ := incomp_of_not_hasCycle_of_ne hacyc (hne i)
    exact forall_ne_comp_of_not_isPrefix h₂ h₁ u

/-- If `E` has no directed cycles and `ringChar K = 2`, then `x ∈ K_L ∩ [L, L]` holds if and only
if $x = \sum_{i=1}^k a_i p_i p_i^* + \sum_{i=1}^l b_i (t_i q_i^* - q_i t_i^*)$ with
$\sum_{i=1}^k a_i \varepsilon_{r(p_i)} \in \mathrm{span}_K \{B_v\}$ and $t_i \neq q_i$. -/
theorem mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_of_ringChar_eq_two
    (hacyc : ¬ HasCycle E) (hchar : ringChar K = 2) (x : LeavittPathAlgebra K E) :
    x ∈ skewSubmodule K (A := LeavittPathAlgebra K E) ⊓
        lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K E)) ↔
      ∃ (k l : ℕ) (a : Fin k → K) (b : Fin l → K)
        (p : Fin k → TauCeti.Quiver.TotalPath E)
        (wt : Fin l → E) (t q : ∀ i : Fin l, TotalPathTo (wt i)),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K E) ∧
        (∀ i : Fin l, t i ≠ q i) ∧
        x = (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          ∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2) :=
  mem_skew_inf_lieBracket_top_iff_of_not_hasCycle_two K hacyc
    (@CharTwo.two_eq_zero K _ (ringChar.of_eq hchar)) x

/-- **Non-perfection of the skew-symmetric Lie algebra on graphs with cycles**:
for any field `K` and any directed graph `E` containing a cycle (in particular, whenever
`LeavittPathAlgebra K E` is a simple Leavitt path algebra over a graph containing a cycle),
$\mathbf{K}_{L_K(E)} \neq [\mathbf{K}_{L_K(E)}, \mathbf{K}_{L_K(E)}]$. -/
theorem skewSubmodule_ne_lieBracket_of_hasCycle (hcyc : HasCycle E) :
    skewSubmodule K (A := LeavittPathAlgebra K E) ≠
      lieBracketSubmodule K (skewSubmodule K (A := LeavittPathAlgebra K E)) := by
  obtain ⟨v, c, hc⟩ := hcyc
  obtain ⟨hskew, -, hnot_comm⟩ :=
    leavittGhostPath_sub_leavittPath_mem_skew_notMem_lieBracket_top K c hc.length_pos
  intro heq
  rw [heq] at hskew
  exact hnot_comm (lieBracketSubmodule_mono K (le_top : skewSubmodule K ≤ ⊤) hskew)

end CorollariesAndMainProp

end Papers.arxiv_2503_19291
