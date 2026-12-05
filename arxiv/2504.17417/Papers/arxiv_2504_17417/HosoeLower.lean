module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2504_17417.HosoeCactus
import Papers.arxiv_2504_17417.HosoeUpper
import Papers.arxiv_2504_17417.OutputJordan
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Lower Bound of Hosoe's Theorem (`d_c = max |Z|`)

This module proves the lower bound of Hosoe's generic controllability dimension theorem under
input-accessibility, and derives the full equality `d_c = max |Z|` and structural controllability
characterization from Section III.A of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi,
*"Obtaining Structural Network Controllability with Higher-Order Local Dynamics"*
(`arXiv:2504.17417`).

## Main declarations

- `Papers.arxiv_2504_17417.StructuredSystem.maxDisjointCoverSize_le_genericControllabilityDim`.
- `Papers.arxiv_2504_17417.StructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize`.
- `Papers.arxiv_2504_17417.StructuredSystem.isStructurallyControllable_iff_exists_cover`.

## Source correspondence

- Section III.A, Theorem 1 (`\label{thm:gen_dim}`, lines 181–183):
  `StructuredSystem.maxDisjointCoverSize_le_genericControllabilityDim`,
  `StructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize`,
  `StructuredSystem.isStructurallyControllable_iff_exists_cover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17417

open scoped Matrix

section LowerBound

/-- Lower bound of Hosoe's theorem: under input-accessibility, the generic controllability
dimension is at least `sys.maxDisjointCoverSize`. -/
theorem StructuredSystem.maxDisjointCoverSize_le_genericControllabilityDim
    {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible) :
    sys.maxDisjointCoverSize ≤ sys.genericControllabilityDim := by
  classical
  obtain ⟨Z, ⟨C, hval, hdisj, hcov⟩, hZcard⟩ := sys.exists_disjointCoverable_card_eq
  rw [← hZcard]
  obtain ⟨par, rk, cIdx, cNext, cLen, cPos, cVert, cRoot,
    hpar_adj, hcNext_adj, hpar_stem, hpar_stem_cl, hpar_rk, hpar_stem_inj,
    hcVert_inj, hcIdx_vert, hcIdx_some, hcyc_iff, hcNext_vert, hcNext_none,
    hpar_disj_cn, hpar_cyc_root, hpar_chain, hrk_cyc⟩ := exists_cactus_forest_map hacc hval hdisj
  let cw (a : Fin C.cycles.length) : ℝ := (a.1 : ℝ) + 1
  have hcw_pos (a : Fin C.cycles.length) : 0 < cw a := by dsimp [cw]; positivity
  have hcw_ne (a : Fin C.cycles.length) : (cw a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hcw_pos a))
  let A : Matrix V V ℝ := Matrix.of fun i j ↦
    match cIdx j with
    | some a => if cNext j = some i then cw a else if par i = some (.inl j) then 1 else 0
    | none => if par i = some (.inl j) then 1 else 0
  let B : Matrix V U ℝ := Matrix.of fun i s ↦
    if par i = some (.inr s) then 1 else 0
  have hAB : sys.IsRealization A B := by
    refine ⟨fun i j hfalse ↦ ?_, fun i s hfalse ↦ ?_⟩
    · dsimp only [A, Matrix.of_apply]
      have hadj_not : ¬ sys.systemDigraph.Adj (.inl j) (.inl i) := by
        rw [sys.systemDigraph_adj_inl_inl, hfalse]; decide
      cases cIdx j with
      | none =>
        dsimp only; split_ifs with hp
        · exact (hadj_not (hpar_adj i (.inl j) hp)).elim
        · rfl
      | some a =>
        dsimp only; split_ifs with hcn hp
        · exact (hadj_not (hcNext_adj j i hcn)).elim
        · exact (hadj_not (hpar_adj i (.inl j) hp)).elim
        · rfl
    · dsimp only [B, Matrix.of_apply]; split_ifs with hp
      · exfalso; have h1 := hpar_adj i (.inr s) hp
        rw [sys.systemDigraph_adj_inr_inl, hfalse] at h1; cases h1
      · rfl
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  let Aℂ : Matrix V V ℂ := A.map φ
  let Bℂ : Matrix V U ℂ := B.map φ
  have hAℂ_entry (i j : V) :
      Aℂ i j = (match cIdx j with
        | some a =>
          if cNext j = some i then (cw a : ℂ) else if par i = some (.inl j) then 1 else 0
        | none => if par i = some (.inl j) then 1 else 0) := by
    dsimp only [Aℂ, A, Matrix.map_apply, Matrix.of_apply]
    cases cIdx j <;> dsimp only <;> split_ifs <;> simp [φ]
  have hAℂT_noncyc (v : V → ℂ) {j : V} (hj : cIdx j = none) :
      (Aℂᵀ *ᵥ v) j = ∑ i : V, if par i = some (.inl j) then v i else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hAℂ_entry, hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  have hAℂT_cyc (v : V → ℂ) (a : Fin C.cycles.length) (j : Fin (cLen a)) :
      (Aℂᵀ *ᵥ v) (cVert a j) =
        (cw a : ℂ) * v (cVert a ⟨(j.1 + 1) % cLen a, Nat.mod_lt _ (cPos a)⟩) +
          ∑ i : V, if par i = some (.inl (cVert a j)) then v i else 0 := by
    let nxt : V := cVert a ⟨(j.1 + 1) % cLen a, Nat.mod_lt _ (cPos a)⟩
    have hcn : cNext (cVert a j) = some nxt := hcNext_vert a j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hAℂ_entry, hcIdx_vert a j, hcn]
    have hsplit : ∀ i : V,
        (if some nxt = some i then (cw a : ℂ)
          else if par i = some (.inl (cVert a j)) then 1 else 0) * v i =
        (if i = nxt then (cw a : ℂ) * v i else 0) +
          (if par i = some (.inl (cVert a j)) then v i else 0) := by
      intro i; by_cases hi : i = nxt
      · subst hi
        have hnp : par nxt ≠ some (.inl (cVert a j)) := fun hp ↦ hpar_disj_cn _ _ hp hcn
        simp [hnp]
      · have hne : some nxt ≠ some i := fun h ↦ hi (Option.some.inj h).symm
        simp [hi, hne]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nxt]
  have hBℂT_apply (v : V → ℂ) (s : U) :
      (Bℂᵀ *ᵥ v) s = ∑ i : V, if par i = some (.inr s) then v i else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bℂ, B, Matrix.map_apply,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [φ]
  let V_stem := {v : V // v ∈ stemSet C}
  let V_rest := {v : V // v ∉ stemSet C}
  have hA_stem_zero (i : V_stem) (j : V_rest) : A i.1 j.1 = 0 := by
    dsimp only [A, Matrix.of_apply]
    have hnp : par i.1 ≠ some (.inl j.1) := fun hp ↦ j.2 (hpar_stem_cl j.1 i.1 i.2 hp)
    cases hci : cIdx j.1 with
    | none => simp [hnp]
    | some a =>
      have hncn : cNext j.1 ≠ some i.1 := by
        intro hcn; obtain ⟨idx, hidx⟩ := hcIdx_some hci
        rw [← hidx, hcNext_vert a idx] at hcn; have hi_eq := Option.some.inj hcn
        have hi_cyc : i.1 ∈ cycSet C := (hcyc_iff i.1).mpr (by rw [← hi_eq, hcIdx_vert]; rfl)
        exact Finset.disjoint_left.mp (disjoint_stemSet_cycSet hdisj) i.2 hi_cyc
      simp [hnp, hncn]
  let A_stem : Matrix V_stem V_stem ℝ := A.submatrix Subtype.val Subtype.val
  let B_stem : Matrix V_stem U ℝ := B.submatrix Subtype.val id
  let A_rest : Matrix V_rest V_rest ℝ := A.submatrix Subtype.val Subtype.val
  let A_rest_ℂ : Matrix V_rest V_rest ℂ := A_rest.map φ
  -- Step 2: `(A_stem, B_stem)` is controllable via PBH.
  have hctrl_stem : Matrix.IsControllable A_stem B_stem := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv_ne hAv hBv
    let S_nz : Finset V_stem := Finset.univ.filter fun i ↦ v i ≠ 0
    have hS_ne : S_nz.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hv_ne (_root_.funext fun i ↦ by
        by_contra hvi
        have : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
        rw [h] at this; exact Finset.notMem_empty _ this)
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S_nz.exists_min_image (fun i : V_stem ↦ rk i.1) hS_ne
    have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    cases hpi₀ : par i₀.1 with
    | none => exact hpar_stem i₀.1 i₀.2 hpi₀
    | some w =>
      cases w with
      | inl u =>
        have huS : u ∈ stemSet C := hpar_stem_cl u i₀.1 i₀.2 hpi₀
        have hu_rk : rk u < rk i₀.1 := hpar_rk u i₀.1 hpi₀
        have hvu : v ⟨u, huS⟩ = 0 := by
          by_contra hne
          have hle := hi₀_min ⟨u, huS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          dsimp only at hle; omega
        have hu_nc : cIdx u = none := Option.not_isSome_iff_eq_none.mp
          (by rw [← hcyc_iff]; exact Finset.disjoint_left.mp (disjoint_stemSet_cycSet hdisj) huS)
        have heq := congrFun hAv ⟨u, huS⟩
        simp only [Pi.smul_apply, hvu, smul_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.transpose_apply, A_stem, Matrix.submatrix_apply] at heq
        have hsum : (∑ i : V_stem, φ (A i.1 u) * v i) = v i₀ := by
          rw [Finset.sum_eq_single i₀]
          · dsimp only [A, Matrix.of_apply]; rw [hu_nc]; simp [hpi₀, φ]
          · intro i _ hne
            have hnp : par i.1 ≠ some (.inl u) := fun hp ↦
              hne (Subtype.ext (hpar_stem_inj i.1 i₀.1 (.inl u) hp hpi₀ i.2 i₀.2))
            dsimp only [A, Matrix.of_apply]; rw [hu_nc]; simp [hnp, φ]
          · intro hm; exact (hm (Finset.mem_univ i₀)).elim
        rw [hsum] at heq; exact hvi₀ heq
      | inr s =>
        have heq := congrFun hBv s
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.transpose_apply, B_stem, Matrix.submatrix_apply, id_eq] at heq
        have hsum : (∑ i : V_stem, φ (B i.1 s) * v i) = v i₀ := by
          rw [Finset.sum_eq_single i₀]
          · dsimp only [B, Matrix.of_apply]; simp [hpi₀, φ]
          · intro i _ hne
            have hnp : par i.1 ≠ some (.inr s) := fun hp ↦
              hne (Subtype.ext (hpar_stem_inj i.1 i₀.1 (.inr s) hp hpi₀ i.2 i₀.2))
            dsimp only [B, Matrix.of_apply]; simp [hnp, φ]
          · intro hm; exact (hm (Finset.mem_univ i₀)).elim
        rw [hsum] at heq; exact hvi₀ heq
  -- Block rank `brk`, block root `bRoot`, and downward block step `stepDown`.
  let brk (v : V) : ℕ :=
    match cIdx v with
    | some a => rk (cVert a (cRoot a))
    | none => rk v
  let bRoot (v : V) : V :=
    match cIdx v with
    | some a => cVert a (cRoot a)
    | none => v
  let stepDown (v : V) : Option (SystemNode V U) := par (bRoot v)
  have hbrk_le_rk (v : V) : brk v ≤ rk v := by
    dsimp only [brk]; cases h : cIdx v with
    | none => exact le_rfl
    | some a => obtain ⟨j, rfl⟩ := hcIdx_some h; exact hrk_cyc a j
  have hpar_bRoot {v : V} {w : SystemNode V U} (hp : par v = some w) : bRoot v = v := by
    dsimp only [bRoot]; cases h : cIdx v with
    | none => rfl
    | some a =>
      obtain ⟨j, rfl⟩ := hcIdx_some h
      have hj : j = cRoot a := by
        by_contra hne; rw [(hpar_cyc_root a).2 j hne] at hp; cases hp
      subst hj; rfl
  have hpar_brk {u v : V} (hp : par v = some (.inl u)) : brk u < brk v := by
    have hrv : brk v = rk v := by
      dsimp only [brk]; cases h : cIdx v with
      | none => rfl
      | some a =>
        have hr := hpar_bRoot hp; dsimp only [bRoot] at hr ⊢
        rw [h] at hr; dsimp only at hr; rw [hr]
    exact lt_of_le_of_lt (hbrk_le_rk u) (hrv ▸ hpar_rk u v hp)
  have hstepDown_brk {u v : V} (hs : stepDown v = some (.inl u)) : brk u < brk v := by
    have hlt := hpar_brk hs
    have hbr : brk (bRoot v) = brk v := by
      dsimp only [brk, bRoot]; cases h : cIdx v with
      | none => dsimp only; rw [h]
      | some a => dsimp only; rw [hcIdx_vert a (cRoot a)]
    rwa [hbr] at hlt
  let maxBrk : ℕ := Finset.univ.sup brk
  have hbrk_le_max (v : V) : brk v ≤ maxBrk := Finset.le_sup (f := brk) (Finset.mem_univ v)
  -- Step 3: For every `μ ≠ 0`, `primaryUncontrollableSubspace Aℂ Bℂ μ = ⊥`.
  have hpbh_nonzero (μ : ℂ) (hμ : μ ≠ 0) (v : V → ℂ)
      (hAv : Aℂᵀ *ᵥ v = μ • v) (hBv : Bℂᵀ *ᵥ v = 0) : v = 0 := by
    by_contra hv_ne
    let S_nz : Finset V := Finset.univ.filter fun x ↦ v x ≠ 0
    have hS_ne : S_nz.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hv_ne (_root_.funext fun x ↦ by
        by_contra hvx
        have : x ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩
        rw [h] at this; exact Finset.notMem_empty _ this)
    obtain ⟨x_max, hxm_mem, hxm_max⟩ := S_nz.exists_max_image brk hS_ne
    have hvxm : v x_max ≠ 0 := (Finset.mem_filter.mp hxm_mem).2
    have hv_zero_gt (y : V) (hgt : brk x_max < brk y) : v y = 0 := by
      by_contra hne
      have hle := hxm_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩); omega
    obtain ⟨a_star, ha_star⟩ : ∃ a_star : Fin C.cycles.length, cIdx x_max = some a_star := by
      cases hci : cIdx x_max with
      | some a => exact ⟨a, rfl⟩
      | none =>
        exfalso; have heq := congrFun hAv x_max
        rw [hAℂT_noncyc v hci, Pi.smul_apply, smul_eq_mul] at heq
        have hsum0 : (∑ i : V, if par i = some (.inl x_max) then v i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            split_ifs with hp
            · exact hv_zero_gt i (hpar_brk hp)
            · rfl
        rw [hsum0] at heq; exact mul_ne_zero hμ hvxm heq.symm
    have hstar_rec (j : Fin (cLen a_star)) :
        μ * v (cVert a_star j) =
          (cw a_star : ℂ) *
            v (cVert a_star ⟨(j.1 + 1) % cLen a_star, Nat.mod_lt _ (cPos a_star)⟩) := by
      have heq := congrFun hAv (cVert a_star j)
      rw [hAℂT_cyc v a_star j, Pi.smul_apply, smul_eq_mul] at heq
      have hbrk_eq : brk (cVert a_star j) = brk x_max := by
        dsimp only [brk]; rw [hcIdx_vert a_star j, ha_star]
      have hsum0 : (∑ i : V, if par i = some (.inl (cVert a_star j)) then v i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          split_ifs with hp
          · exact hv_zero_gt i (hbrk_eq ▸ hpar_brk hp)
          · rfl
      rw [hsum0, add_zero] at heq; exact heq.symm
    have hnorm_μ : ‖μ‖ = cw a_star := by
      obtain ⟨j₀, hj₀⟩ := hcIdx_some ha_star
      have hpow := cycle_homog_pow (cPos a_star) hstar_rec j₀ (cLen a_star)
      have hmod : (j₀.1 + cLen a_star) % cLen a_star = j₀.1 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
      have hfj : (⟨(j₀.1 + cLen a_star) % cLen a_star, Nat.mod_lt _ (cPos a_star)⟩ :
          Fin (cLen a_star)) = j₀ := Fin.ext hmod
      rw [hfj, hj₀] at hpow
      have hpow_eq : μ ^ cLen a_star = (cw a_star : ℂ) ^ cLen a_star :=
        mul_right_cancel₀ hvxm hpow
      have hn : ‖μ‖ ^ cLen a_star = (cw a_star) ^ cLen a_star := by
        have h1 := congrArg norm hpow_eq
        simp only [norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (hcw_pos a_star))] at h1
        exact h1
      exact (pow_left_inj₀ (norm_nonneg μ)
        (le_of_lt (hcw_pos a_star)) (ne_of_gt (cPos a_star))).mp hn
    have hstep_ne_none_of_step {x : V} (hx : stepDown x ≠ none) {u : V}
        (hxu : stepDown x = some (.inl u)) : stepDown u ≠ none := by
      dsimp only [stepDown, bRoot]; cases hcu : cIdx u with
      | some b => exact (hpar_cyc_root b).1
      | none => exact hpar_chain (bRoot x) u hxu hcu
    have hex_chain : ∀ k : ℕ, ∀ x : V, brk x ≤ k → stepDown x ≠ none →
        ∃ (l : List V) (s_star : U), l.head? = some x ∧
          (∀ i (hi : i + 1 < l.length), stepDown (l[i]'(by omega)) = some (.inl (l[i + 1]'hi))) ∧
          (∃ z, l.getLast? = some z ∧ stepDown z = some (.inr s_star)) := by
      intro k; induction k with
      | zero =>
        intro x hkx hx_ne
        cases hs : stepDown x with
        | none => exact (hx_ne hs).elim
        | some w =>
          cases w with
          | inl u => have := hstepDown_brk hs; omega
          | inr s => exact ⟨[x], s, rfl, fun _ hi ↦ by simp at hi, ⟨x, rfl, hs⟩⟩
      | succ k ih =>
        intro x hkx hx_ne
        cases hs : stepDown x with
        | none => exact (hx_ne hs).elim
        | some w =>
          cases w with
          | inr s => exact ⟨[x], s, rfl, fun _ hi ↦ by simp at hi, ⟨x, rfl, hs⟩⟩
          | inl u =>
            have hku : brk u ≤ k := by have := hstepDown_brk hs; omega
            obtain ⟨l', s_star, hl'h, hl'step, z, hzlast, hzs⟩ :=
              ih u hku (hstep_ne_none_of_step hx_ne hs)
            refine ⟨x :: l', s_star, rfl, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero =>
                have hne' : l' ≠ [] := by intro h; subst h; simp at hl'h
                have h0 : l'[0]'(List.length_pos_iff.mpr hne') = u := by
                  rw [← List.head_eq_getElem_zero hne']
                  exact Option.some.inj ((List.head?_eq_some_head hne').symm.trans hl'h)
                simpa [h0] using hs
              | succ i' => exact hl'step i' (by simp at hi; omega)
            · have hne' : l' ≠ [] := by intro h; subst h; simp at hl'h
              exact ⟨z, by rw [List.getLast?_cons_of_ne_nil hne']; exact hzlast, hzs⟩
    have hroot_step_ne : stepDown (cVert a_star (cRoot a_star)) ≠ none := by
      dsimp only [stepDown, bRoot]
      rw [hcIdx_vert a_star (cRoot a_star)]; exact (hpar_cyc_root a_star).1
    obtain ⟨chain, s_star, hch_head, hch_step, z_last, hch_last, hz_step⟩ :=
      hex_chain (brk (cVert a_star (cRoot a_star)))
        (cVert a_star (cRoot a_star)) le_rfl hroot_step_ne
    have hch_ne : chain ≠ [] := by intro h; subst h; simp at hch_head
    have hch_pos : 0 < chain.length := List.length_pos_iff.mpr hch_ne
    have hch_dec : ∀ i j : Fin chain.length, i.1 < j.1 → brk chain[j] < brk chain[i] := by
      have hadj : ∀ i : ℕ, ∀ hi : i + 1 < chain.length,
          brk (chain[i + 1]'hi) < brk (chain[i]'(by omega)) :=
        fun i hi ↦ hstepDown_brk (hch_step i hi)
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
      induction d generalizing j with
      | zero =>
        have hjeq : j.1 = i.1 + 1 := by omega
        simp only [Fin.getElem_fin, hjeq]; exact hadj i.1 (by omega)
      | succ d ih =>
        have hlt1 : i.1 + 1 + d < chain.length := by have := j.isLt; omega
        have h1 := ih ⟨i.1 + 1 + d, hlt1⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only [Fin.getElem_fin] at h1
        have h2 := hadj (i.1 + 1 + d) (by omega)
        have hjeq : j.1 = i.1 + 1 + d + 1 := by omega
        simp only [Fin.getElem_fin, hjeq]; exact lt_trans h2 h1
    let sameBlock (y z : V) : Prop := y = z ∨ ∃ b, cIdx y = some b ∧ cIdx z = some b
    have hsame_brk {y z : V} (h : sameBlock y z) : brk y = brk z := by
      rcases h with rfl | ⟨b, hy, hz⟩
      · rfl
      · dsimp only [brk]; rw [hy, hz]
    have hsame_bRoot {y z : V} (h : sameBlock y z) : bRoot y = bRoot z := by
      rcases h with rfl | ⟨b, hy, hz⟩
      · rfl
      · dsimp only [bRoot]; rw [hy, hz]
    let InAnc (y : V) : Prop := ∃ t : Fin chain.length, sameBlock y chain[t]
    have hInAnc_par {i : V} {w : SystemNode V U} (hi : InAnc i) (hp : par i = some w) :
        ∃ t : Fin chain.length, i = bRoot chain[t] ∧ stepDown chain[t] = some w := by
      obtain ⟨t, ht⟩ := hi
      have hir : i = bRoot chain[t] := (hpar_bRoot hp).symm.trans (hsame_bRoot ht)
      exact ⟨t, hir, by dsimp only [stepDown]; rw [← hir, hp]⟩
    have hInAnc_closed {i u : V} (hi : InAnc i) (hp : par i = some (.inl u)) : InAnc u := by
      obtain ⟨t, _, hst⟩ := hInAnc_par hi hp
      by_cases hlt : t.1 + 1 < chain.length
      · have heq := hch_step t.1 hlt
        change stepDown (chain[t.1]'t.isLt) = some (.inl u) at hst
        rw [hst, Option.some.injEq, Sum.inl.injEq] at heq
        exact ⟨⟨t.1 + 1, hlt⟩, .inl heq⟩
      · exfalso
        have htlast : t.1 = chain.length - 1 := by have := t.isLt; omega
        have hzt : chain[t] = z_last := by
          have hl : chain[chain.length - 1]'(Nat.sub_lt hch_pos Nat.zero_lt_one) = z_last := by
            rw [← List.getLast_eq_getElem hch_ne]
            exact Option.some.inj ((List.getLast?_eq_some_getLast hch_ne).symm.trans hch_last)
          have htf : t = ⟨chain.length - 1, Nat.sub_lt hch_pos Nat.zero_lt_one⟩ := Fin.ext htlast
          subst htf; exact hl
        rw [hzt, hz_step] at hst; cases hst
    -- Downward strong induction on `brk`: `¬ InAnc y → v y = 0`.
    have hv_zero_not_anc : ∀ d : ℕ, ∀ y : V, maxBrk - brk y ≤ d → ¬ InAnc y → v y = 0 := by
      intro d; induction d with
      | zero =>
        intro y hd hny
        have hby : brk y = maxBrk := by have := hbrk_le_max y; omega
        have hno_child (z : V) (hz : brk z = maxBrk) (i : V) : par i ≠ some (.inl z) := fun hp ↦ by
          have := hpar_brk hp; have := hbrk_le_max i; omega
        cases hci : cIdx y with
        | none =>
          have heq := congrFun hAv y; rw [hAℂT_noncyc v hci, Pi.smul_apply, smul_eq_mul] at heq
          have hsum0 : (∑ i : V, if par i = some (.inl y) then v i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hp ↦ (hno_child y hby i hp).elim
          rw [hsum0] at heq; exact (mul_eq_zero.mp heq.symm).resolve_left hμ
        | some b =>
          have hb_ne : b ≠ a_star := by
            intro hba; subst hba; apply hny; refine ⟨⟨0, hch_pos⟩, .inr ⟨b, hci, ?_⟩⟩
            have h0 : chain[0]'hch_pos = cVert b (cRoot b) := by
              rw [← List.head_eq_getElem_zero hch_ne]
              exact Option.some.inj ((List.head?_eq_some_head hch_ne).symm.trans hch_head)
            simpa [h0] using hcIdx_vert b (cRoot b)
          obtain ⟨j, rfl⟩ := hcIdx_some hci
          have hbrec (j' : Fin (cLen b)) :
              μ * v (cVert b j') =
                (cw b : ℂ) * v (cVert b ⟨(j'.1 + 1) % cLen b, Nat.mod_lt _ (cPos b)⟩) := by
            have heq := congrFun hAv (cVert b j')
            rw [hAℂT_cyc v b j', Pi.smul_apply, smul_eq_mul] at heq
            have hbr' : brk (cVert b j') = maxBrk := by
              have : brk (cVert b j') = brk (cVert b j) := by
                dsimp [brk]; rw [hcIdx_vert, hcIdx_vert]
              omega
            have hsum0 : (∑ i : V, if par i = some (.inl (cVert b j')) then v i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦
                ite_eq_right_iff.mpr fun hp ↦ (hno_child _ hbr' i hp).elim
            rw [hsum0, add_zero] at heq; exact heq.symm
          by_contra hvj
          have hpow := cycle_homog_pow (cPos b) hbrec j (cLen b)
          have hmod : (j.1 + cLen b) % cLen b = j.1 := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [(Fin.ext hmod :
              (⟨(j.1 + cLen b) % cLen b, Nat.mod_lt _ (cPos b)⟩ : Fin (cLen b)) = j)] at hpow
          have hpow_eq := mul_right_cancel₀ hvj hpow
          have hn : ‖μ‖ ^ cLen b = (cw b) ^ cLen b := by
            have h1 := congrArg norm hpow_eq
            simp only [norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt (hcw_pos b))] at h1
            exact h1
          have hcw_eq : cw a_star = cw b :=
            hnorm_μ ▸
              (pow_left_inj₀ (norm_nonneg μ) (le_of_lt (hcw_pos b)) (ne_of_gt (cPos b))).mp hn
          exact hb_ne (Fin.ext (by
            have : (a_star.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := hcw_eq
            have : (a_star.1 : ℝ) = (b.1 : ℝ) := by linarith
            exact_mod_cast this.symm))
      | succ d ih =>
        intro y hd hny
        cases hci : cIdx y with
        | none =>
          have heq := congrFun hAv y; rw [hAℂT_noncyc v hci, Pi.smul_apply, smul_eq_mul] at heq
          have hsum0 : (∑ i : V, if par i = some (.inl y) then v i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              split_ifs with hp
              · have hlt := hpar_brk hp; have hle := hbrk_le_max i
                exact ih i (by omega) fun hi ↦ hny (hInAnc_closed hi hp)
              · rfl
          rw [hsum0] at heq; exact (mul_eq_zero.mp heq.symm).resolve_left hμ
        | some b =>
          have hb_ne : b ≠ a_star := by
            intro hba; subst hba; apply hny; refine ⟨⟨0, hch_pos⟩, .inr ⟨b, hci, ?_⟩⟩
            have h0 : chain[0]'hch_pos = cVert b (cRoot b) := by
              rw [← List.head_eq_getElem_zero hch_ne]
              exact Option.some.inj ((List.head?_eq_some_head hch_ne).symm.trans hch_head)
            simpa [h0] using hcIdx_vert b (cRoot b)
          obtain ⟨j, rfl⟩ := hcIdx_some hci
          have hny' (j' : Fin (cLen b)) : ¬ InAnc (cVert b j') := fun ⟨t, ht⟩ ↦
            hny ⟨t, by
              rcases ht with hEq | ⟨b', hb1, hb2⟩
              · exact .inr ⟨b, hcIdx_vert b j, hEq ▸ hcIdx_vert b j'⟩
              · rw [hcIdx_vert b j'] at hb1
                exact .inr ⟨b, hcIdx_vert b j, Option.some.inj hb1 ▸ hb2⟩⟩
          have hbrec (j' : Fin (cLen b)) :
              μ * v (cVert b j') =
                (cw b : ℂ) * v (cVert b ⟨(j'.1 + 1) % cLen b, Nat.mod_lt _ (cPos b)⟩) := by
            have heq := congrFun hAv (cVert b j')
            rw [hAℂT_cyc v b j', Pi.smul_apply, smul_eq_mul] at heq
            have hbr' : brk (cVert b j') = brk (cVert b j) := by
              dsimp only [brk]; rw [hcIdx_vert, hcIdx_vert]
            have hsum0 : (∑ i : V, if par i = some (.inl (cVert b j')) then v i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                split_ifs with hp
                · have hlt := hpar_brk hp; have hle := hbrk_le_max i
                  exact ih i (by omega) fun hi ↦ hny' j' (hInAnc_closed hi hp)
                · rfl
            rw [hsum0, add_zero] at heq; exact heq.symm
          by_contra hvj
          have hpow := cycle_homog_pow (cPos b) hbrec j (cLen b)
          have hmod : (j.1 + cLen b) % cLen b = j.1 := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [(Fin.ext hmod :
              (⟨(j.1 + cLen b) % cLen b, Nat.mod_lt _ (cPos b)⟩ : Fin (cLen b)) = j)] at hpow
          have hpow_eq := mul_right_cancel₀ hvj hpow
          have hn : ‖μ‖ ^ cLen b = (cw b) ^ cLen b := by
            have h1 := congrArg norm hpow_eq
            simp only [norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt (hcw_pos b))] at h1
            exact h1
          have hcw_eq : cw a_star = cw b :=
            hnorm_μ ▸
              (pow_left_inj₀ (norm_nonneg μ) (le_of_lt (hcw_pos b)) (ne_of_gt (cPos b))).mp hn
          exact hb_ne (Fin.ext (by
            have : (a_star.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := hcw_eq
            have : (a_star.1 : ℝ) = (b.1 : ℝ) := by linarith
            exact_mod_cast this.symm))
    -- Propagate `v (bRoot chain[t]) ≠ 0` along `t = 0, ..., chain.length - 1`.
    have hanc_ne : ∀ t : ℕ, ∀ ht : t < chain.length, v (bRoot (chain[t]'ht)) ≠ 0 := by
      intro t; induction t with
      | zero =>
        intro ht
        have h0 : chain[0]'ht = cVert a_star (cRoot a_star) := by
          rw [← List.head_eq_getElem_zero hch_ne]
          exact Option.some.inj ((List.head?_eq_some_head hch_ne).symm.trans hch_head)
        have hbr0 : bRoot (chain[0]'ht) = cVert a_star (cRoot a_star) := by
          rw [h0]; dsimp only [bRoot]; rw [hcIdx_vert a_star (cRoot a_star)]
        rw [hbr0]; obtain ⟨j₀, hj₀⟩ := hcIdx_some ha_star
        intro hzero
        have hstep_bwd (j : Fin (cLen a_star))
            (hn : v (cVert a_star ⟨(j.1 + 1) % cLen a_star, Nat.mod_lt _ (cPos a_star)⟩) = 0) :
            v (cVert a_star j) = 0 := by
          have h1 := hstar_rec j; rw [hn, mul_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_left hμ
        have hall0 : ∀ d : ℕ, v (cVert a_star ⟨((cRoot a_star).1 + d) % cLen a_star,
            Nat.mod_lt _ (cPos a_star)⟩) = 0 := by
          intro d; induction d with
          | zero => simpa [Nat.mod_eq_of_lt (cRoot a_star).isLt] using hzero
          | succ d ih =>
            have h1 := hstar_rec ⟨((cRoot a_star).1 + d) % cLen a_star, Nat.mod_lt _ (cPos a_star)⟩
            rw [ih, mul_zero] at h1
            have hmod : (((cRoot a_star).1 + d) % cLen a_star + 1) % cLen a_star =
                ((cRoot a_star).1 + (d + 1)) % cLen a_star :=
              Nat.mod_add_mod _ _ _
            have hf := (mul_eq_zero.mp h1.symm).resolve_left (hcw_ne a_star)
            exact (Fin.ext hmod : (⟨(((cRoot a_star).1 + d) % cLen a_star + 1) % cLen a_star,
              Nat.mod_lt _ (cPos a_star)⟩ : Fin (cLen a_star)) =
              ⟨((cRoot a_star).1 + (d + 1)) % cLen a_star, Nat.mod_lt _ (cPos a_star)⟩) ▸ hf
        have hland : ((cRoot a_star).1 + (j₀.1 + cLen a_star - (cRoot a_star).1)) % cLen a_star =
            j₀.1 := by
          have hle : (cRoot a_star).1 ≤ j₀.1 + cLen a_star := by have := (cRoot a_star).isLt; omega
          rw [Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
        have hvj₀ : v (cVert a_star j₀) = 0 :=
          (Fin.ext hland : (⟨((cRoot a_star).1 + (j₀.1 + cLen a_star - (cRoot a_star).1)) %
            cLen a_star, Nat.mod_lt _ (cPos a_star)⟩ : Fin (cLen a_star)) = j₀) ▸
            hall0 (j₀.1 + cLen a_star - (cRoot a_star).1)
        exact hvxm (hj₀ ▸ hvj₀)
      | succ t ih =>
        intro ht
        have hvprev : v (bRoot (chain[t]'(by omega))) ≠ 0 := ih (by omega)
        have hst : par (bRoot (chain[t]'(by omega))) = some (.inl (chain[t + 1]'ht)) :=
          hch_step t ht
        have huniq_child (u : V) (hu : sameBlock u (chain[t + 1]'ht)) (i : V)
            (hpi : par i = some (.inl u)) (hvi : v i ≠ 0) :
            i = bRoot (chain[t]'(by omega)) ∧ u = chain[t + 1]'ht := by
          have hiA : InAnc i := by
            by_contra hni; exact hvi (hv_zero_not_anc (maxBrk - brk i) i le_rfl hni)
          obtain ⟨t', hi_eq, hst'⟩ := hInAnc_par hiA hpi
          have ht'_lt : t'.1 + 1 < chain.length := by
            by_contra hge
            have htlast : t'.1 = chain.length - 1 := by have := t'.isLt; omega
            have hzt : chain[t'] = z_last := by
              have hl : chain[chain.length - 1]'(Nat.sub_lt hch_pos Nat.zero_lt_one) = z_last := by
                rw [← List.getLast_eq_getElem hch_ne]
                exact Option.some.inj ((List.getLast?_eq_some_getLast hch_ne).symm.trans hch_last)
              have htf : t' = ⟨chain.length - 1, Nat.sub_lt hch_pos Nat.zero_lt_one⟩ :=
                Fin.ext htlast
              subst htf; exact hl
            rw [hzt, hz_step] at hst'; cases hst'
          have hu_eq : chain[t'.1 + 1]'ht'_lt = u :=
            Sum.inl.inj (Option.some.inj ((hch_step t'.1 ht'_lt).symm.trans hst'))
          have hbrk_eq : brk (chain[t'.1 + 1]'ht'_lt) = brk (chain[t + 1]'ht) :=
            hu_eq.symm ▸ hsame_brk hu
          have ht'_eq : t'.1 = t := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · have hdec := hch_dec ⟨t'.1 + 1, ht'_lt⟩ ⟨t + 1, ht⟩ (by dsimp; omega)
              dsimp only [Fin.getElem_fin] at hdec; omega
            · have hdec := hch_dec ⟨t + 1, ht⟩ ⟨t'.1 + 1, ht'_lt⟩ (by dsimp; omega)
              dsimp only [Fin.getElem_fin] at hdec; omega
          have hfin : (chain[t'] : V) = chain[t]'(by omega) := by
            simp only [Fin.getElem_fin, ht'_eq]
          refine ⟨hi_eq.trans (congrArg bRoot hfin), ?_⟩
          exact hu_eq.symm.trans (by simp only [ht'_eq])
        cases hci : cIdx (chain[t + 1]'ht) with
        | none =>
          have hbr : bRoot (chain[t + 1]'ht) = chain[t + 1]'ht := by
            dsimp only [bRoot]; rw [hci]
          rw [hbr]
          have heq := congrFun hAv (chain[t + 1]'ht)
          rw [hAℂT_noncyc v hci, Pi.smul_apply, smul_eq_mul] at heq
          have hsum : (∑ i : V, if par i = some (.inl (chain[t + 1]'ht)) then v i else 0) =
              v (bRoot (chain[t]'(by omega))) := by
            rw [Finset.sum_eq_single (bRoot (chain[t]'(by omega)))]
            · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hst).elim]
            · intro i _ hne; split_ifs with hpi
              · by_contra hvi
                exact hne (huniq_child _ (.inl rfl) i hpi hvi).1
              · rfl
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hsum] at heq; intro h0; rw [h0, mul_zero] at heq; exact hvprev heq
        | some b =>
          obtain ⟨j₀, hj₀⟩ := hcIdx_some hci
          have hbr : bRoot (chain[t + 1]'ht) = cVert b (cRoot b) := by
            dsimp only [bRoot]; rw [hci]
          rw [hbr]
          have hsum_eq (j : Fin (cLen b)) :
              (∑ i : V, if par i = some (.inl (cVert b j)) then v i else 0) =
                if j = j₀ then v (bRoot (chain[t]'(by omega))) else 0 := by
            have hsb : sameBlock (cVert b j) (chain[t + 1]'ht) := .inr ⟨b, hcIdx_vert b j, hci⟩
            by_cases hjj : j = j₀
            · subst hjj; simp only [↓reduceIte]
              rw [Finset.sum_eq_single (bRoot (chain[t]'(by omega)))]
              · exact ite_eq_left_iff.mpr fun hn ↦ (hn (hj₀.symm ▸ hst)).elim
              · intro i _ hne; split_ifs with hpi
                · by_contra hvi; exact hne (huniq_child _ hsb i hpi hvi).1
                · rfl
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · rw [ite_eq_right_iff.mpr fun heq ↦ (hjj heq).elim]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              split_ifs with hpi
              · by_contra hvi
                have hu := (huniq_child _ hsb i hpi hvi).2
                exact hjj (hcVert_inj b (hu.trans hj₀.symm))
              · rfl
          refine cycle_single_forcing_ne_zero (f := fun k ↦ v (cVert b k))
            (cPos b) hμ (hcw_ne b) hvprev (j₀ := j₀) (fun j hjj ↦ ?_) ?_ (cRoot b)
          · have heq := congrFun hAv (cVert b j)
            rw [hAℂT_cyc v b j, hsum_eq j, ite_eq_right_iff.mpr fun heq ↦ (hjj heq).elim,
              add_zero, Pi.smul_apply, smul_eq_mul] at heq
            exact heq.symm
          · have heq := congrFun hAv (cVert b j₀)
            rw [hAℂT_cyc v b j₀, hsum_eq j₀] at heq
            simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul] at heq
            exact heq.symm
    -- Contradiction at `s_star`: `(Bℂᵀ *ᵥ v) s_star = v (bRoot z_last) ≠ 0`.
    have hlast_idx : chain.length - 1 < chain.length := Nat.sub_lt hch_pos Nat.zero_lt_one
    have hzl_eq : chain[chain.length - 1]'hlast_idx = z_last := by
      rw [← List.getLast_eq_getElem hch_ne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hch_ne).symm.trans hch_last)
    have hvlast : v (bRoot z_last) ≠ 0 := hzl_eq ▸ hanc_ne (chain.length - 1) hlast_idx
    have hB0 := congrFun hBv s_star
    rw [hBℂT_apply v s_star, Pi.zero_apply] at hB0
    have hBsum : (∑ i : V, if par i = some (.inr s_star) then v i else 0) = v (bRoot z_last) := by
      rw [Finset.sum_eq_single (bRoot z_last)]
      · exact ite_eq_left_iff.mpr fun hn ↦ (hn hz_step).elim
      · intro i _ hne; split_ifs with hpi
        · by_contra hvi
          have hiA : InAnc i := by
            by_contra hni; exact hvi (hv_zero_not_anc (maxBrk - brk i) i le_rfl hni)
          obtain ⟨t', hi_eq, hst'⟩ := hInAnc_par hiA hpi
          have ht'_last : t'.1 = chain.length - 1 := by
            by_contra hne_l
            have hlt : t'.1 + 1 < chain.length := by have := t'.isLt; omega
            have h1 := hch_step t'.1 hlt
            change stepDown (chain[t'.1]'t'.isLt) = some (.inr s_star) at hst'
            rw [hst'] at h1; cases h1
          have hch_t' : chain[t'] = z_last := by
            have htf : t' = ⟨chain.length - 1, hlast_idx⟩ := Fin.ext ht'_last
            subst htf; exact hzl_eq
          exact hne (hi_eq.trans (by rw [hch_t']))
        · rfl
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hBsum] at hB0; exact hvlast hB0
  have hprim_bot (μ : ℂ) (hμ : μ ≠ 0) : primaryUncontrollableSubspace Aℂ Bℂ μ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    by_contra hx0
    rw [mem_primaryUncontrollableSubspace_iff] at hx
    let M : Matrix V V ℂ := μ • (1 : Matrix V V ℂ) - Aℂᵀ
    have hM0 : (M ^ minpolyMult Aℂ μ) *ᵥ x = 0 := hx.1
    have hMB (k : ℕ) (hk : k < minpolyMult Aℂ μ) : (Bℂᵀ * M ^ k) *ᵥ x = 0 := hx.2 k hk
    have hpos : 0 < minpolyMult Aℂ μ := by
      by_contra h0; have : minpolyMult Aℂ μ = 0 := by omega
      rw [this, pow_zero, Matrix.one_mulVec] at hM0; exact hx0 hM0
    let K_nz : Finset (Fin (minpolyMult Aℂ μ)) :=
      Finset.univ.filter fun k ↦ (M ^ k.1) *ᵥ x ≠ 0
    have hK_ne : K_nz.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using hx0⟩⟩
    let kmax : Fin (minpolyMult Aℂ μ) := K_nz.max' hK_ne
    let y : V → ℂ := (M ^ kmax.1) *ᵥ x
    have hy_ne : y ≠ 0 := (Finset.mem_filter.mp (K_nz.max'_mem hK_ne)).2
    have hMy : M *ᵥ y = 0 := by
      have hsucc : M *ᵥ y = (M ^ (kmax.1 + 1)) *ᵥ x := by
        dsimp only [y]; rw [Matrix.mulVec_mulVec, ← pow_succ']
      rw [hsucc]
      by_cases hlt : kmax.1 + 1 < minpolyMult Aℂ μ
      · by_contra hne
        have hle := K_nz.le_max' ⟨kmax.1 + 1, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        exact absurd hle (by change ¬ kmax.1 + 1 ≤ kmax.1; omega)
      · have heq : kmax.1 + 1 = minpolyMult Aℂ μ := by have := kmax.isLt; omega
        rw [heq]; exact hM0
    have hAy : Aℂᵀ *ᵥ y = μ • y := by
      dsimp only [M] at hMy
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMy
      exact hMy.symm
    have hBy : Bℂᵀ *ᵥ y = 0 := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec]; exact hMB kmax.1 kmax.isLt
    exact hy_ne (hpbh_nonzero μ hμ y hAy hBy)
  -- Step 4: `A_rest_ℂᵀ` has `(cycSet C).card` distinct nonzero eigenvalues.
  let CycIdx := Σ a : Fin C.cycles.length, Fin (cLen a)
  let lamOf (p : CycIdx) : ℂ :=
    (cw p.1 : ℂ) *
      Complex.exp (Complex.ofReal (2 * Real.pi * (p.2.1 : ℝ) / (cLen p.1 : ℝ)) * Complex.I)
  have hlam_norm (p : CycIdx) : ‖lamOf p‖ = cw p.1 := by
    dsimp only [lamOf]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hcw_pos p.1)),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlam_ne_zero (p : CycIdx) : lamOf p ≠ 0 := by
    intro h0; have := hlam_norm p; rw [h0, norm_zero] at this; linarith [hcw_pos p.1]
  have hlam_inj : Function.Injective lamOf := by
    rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ heq
    have ha_eq : a₁ = a₂ := by
      have hn : cw a₁ = cw a₂ := by rw [← hlam_norm ⟨a₁, k₁⟩, heq, hlam_norm ⟨a₂, k₂⟩]
      exact Fin.ext (by
        have : (a₁.1 : ℝ) + 1 = (a₂.1 : ℝ) + 1 := hn
        have : (a₁.1 : ℝ) = (a₂.1 : ℝ) := by linarith
        exact_mod_cast this)
    subst ha_eq
    have hexp := mul_left_cancel₀ (hcw_ne a₁) heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have him := congrArg Complex.im hm
    have hLpos : (0 : ℝ) < (cLen a₁ : ℝ) := Nat.cast_pos.mpr (cPos a₁)
    have hLne : (cLen a₁ : ℝ) ≠ 0 := ne_of_gt hLpos
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
    have hreal : ((k₁.1 : ℝ) - (k₂.1 : ℝ)) = (m : ℝ) * (cLen a₁ : ℝ) := by
      field_simp [hLne] at him
      linarith
    have hm0 : m = 0 := by
      have hk1 : (k₁.1 : ℝ) < (cLen a₁ : ℝ) := Nat.cast_lt.mpr k₁.isLt
      have hk2 : (k₂.1 : ℝ) < (cLen a₁ : ℝ) := Nat.cast_lt.mpr k₂.isLt
      have hlt1 : (m : ℝ) < 1 := by nlinarith
      have hgt1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have hm1 : m < 1 := by exact_mod_cast hlt1
      have hm2 : -1 < m := by exact_mod_cast hgt1
      omega
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hreal
    have hk_eq : k₁.1 = k₂.1 := by exact_mod_cast hreal
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
  have hcyc_in_rest (a : Fin C.cycles.length) (j : Fin (cLen a)) : cVert a j ∉ stemSet C :=
    fun hS ↦ Finset.disjoint_left.mp (disjoint_stemSet_cycSet hdisj) hS
      ((hcyc_iff (cVert a j)).mpr (by rw [hcIdx_vert a j]; rfl))
  have hArest_noncyc (w : V_rest → ℂ) {x : V_rest} (hx : cIdx x.1 = none) :
      (A_rest_ℂᵀ *ᵥ w) x = ∑ i : V_rest, if par i.1 = some (.inl x.1) then w i else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A_rest_ℂ, A_rest,
      Matrix.map_apply, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := hAℂ_entry i.1 x.1; rw [hx] at h1
    change Aℂ i.1 x.1 * w i = _; rw [h1]; split_ifs <;> simp
  have hArest_cyc (w : V_rest → ℂ) (a : Fin C.cycles.length) (j : Fin (cLen a)) :
      (A_rest_ℂᵀ *ᵥ w) ⟨cVert a j, hcyc_in_rest a j⟩ =
        (cw a : ℂ) * w ⟨cVert a ⟨(j.1 + 1) % cLen a, Nat.mod_lt _ (cPos a)⟩, hcyc_in_rest a _⟩ +
          ∑ i : V_rest, if par i.1 = some (.inl (cVert a j)) then w i else 0 := by
    let nxt : V_rest := ⟨cVert a ⟨(j.1 + 1) % cLen a, Nat.mod_lt _ (cPos a)⟩, hcyc_in_rest a _⟩
    have hcn : cNext (cVert a j) = some nxt.1 := hcNext_vert a j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A_rest_ℂ, A_rest,
      Matrix.map_apply, Matrix.submatrix_apply]
    have hsplit : ∀ i : V_rest,
        φ (A i.1 (cVert a j)) * w i =
          (if i = nxt then (cw a : ℂ) * w i else 0) +
            (if par i.1 = some (.inl (cVert a j)) then w i else 0) := by
      intro i
      have h1 := hAℂ_entry i.1 (cVert a j); rw [hcIdx_vert a j, hcn] at h1
      change Aℂ i.1 (cVert a j) * w i = _; rw [h1]
      by_cases hi : i = nxt
      · subst hi
        have hnp : par nxt.1 ≠ some (.inl (cVert a j)) := fun hp ↦ hpar_disj_cn _ _ hp hcn
        simp [hnp]
      · have hne : some nxt.1 ≠ some i.1 := fun h ↦ hi (Subtype.ext (Option.some.inj h).symm)
        simp [hi, hne]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nxt]
  have heig_exists (p : CycIdx) :
      ∃ w : V_rest → ℂ, w ≠ 0 ∧ A_rest_ℂᵀ *ᵥ w = lamOf p • w := by
    rcases p with ⟨a, k⟩
    let lam : ℂ := lamOf ⟨a, k⟩
    have hlam_nz : lam ≠ 0 := hlam_ne_zero ⟨a, k⟩
    let L : ℕ := cLen a
    have hL : 0 < L := cPos a
    let ζ (j : Fin L) : ℂ :=
      Complex.exp (Complex.ofReal (2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (L : ℝ)) * Complex.I)
    have hζ_rec (j : Fin L) :
        lam * ζ j = (cw a : ℂ) * ζ ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ := by
      dsimp only [lam, lamOf, ζ]
      rw [mul_assoc]; congr 1; rw [← Complex.exp_add]
      by_cases hlt : j.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, ← add_mul, ← Complex.ofReal_add]
        congr 2; dsimp only [L]; push_cast; ring
      · have hlast : j.1 + 1 = L := by have := j.isLt; omega
        rw [hlast, Nat.mod_self, Nat.cast_zero]
        simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rw [← add_mul, ← Complex.ofReal_add]
        have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
        have hjr : (j.1 : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hlast
        have harg : 2 * Real.pi * (k.1 : ℝ) / (cLen a : ℝ) +
            2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (L : ℝ) = (k.1 : ℝ) * (2 * Real.pi) := by
          calc 2 * Real.pi * (k.1 : ℝ) / (cLen a : ℝ) +
                2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (L : ℝ)
              = 2 * Real.pi * (k.1 : ℝ) * ((j.1 : ℝ) + 1) / (L : ℝ) := by dsimp only [L]; ring
            _ = 2 * Real.pi * (k.1 : ℝ) * (L : ℝ) / (L : ℝ) := by rw [hjr]
            _ = (k.1 : ℝ) * (2 * Real.pi) := by rw [mul_div_cancel_right₀ _ hLne]; ring
        rw [harg]
        exact Complex.exp_eq_one_iff.mpr ⟨(k.1 : ℤ), by push_cast; ring⟩
    -- Build `w` by downward recursion on `d = maxBrk - brk x`.
    let brkA : ℕ := brk (cVert a (cRoot a))
    have hbrkA_vert (j : Fin L) : brk (cVert a j) = brkA := by
      dsimp only [brkA, brk]; rw [hcIdx_vert a j, hcIdx_vert a (cRoot a)]
    have hbuild_w : ∀ d : ℕ, ∃ w : V_rest → ℂ,
        (∀ x : V_rest, maxBrk - brk x.1 ≤ d → (A_rest_ℂᵀ *ᵥ w) x = lam * w x) ∧
        (∀ j : Fin L, maxBrk - brk (cVert a j) ≤ d → w ⟨cVert a j, hcyc_in_rest a j⟩ = ζ j) ∧
        (∀ x : V_rest, brkA < brk x.1 → w x = 0) := by
      intro d; induction d with
      | zero =>
        let w0 : V_rest → ℂ := fun x ↦
          match h : cIdx x.1 with
          | some b =>
            if hb : b = a then
              ζ (Fin.cast (congrArg cLen hb) (hcIdx_some h).choose)
            else 0
          | none => 0
        have hw0_a (j : Fin L) : w0 ⟨cVert a j, hcyc_in_rest a j⟩ = ζ j := by
          dsimp only [w0]; split
          · next b h =>
            have hab : b = a := Option.some.inj ((hcIdx_vert a j).symm.trans h).symm
            subst hab; simp only [↓reduceDIte, Fin.cast_refl, id_eq]
            rw [hcVert_inj b (hcIdx_some h).choose_spec]
          · next h => rw [hcIdx_vert a j] at h; cases h
        have hw0_gt (x : V_rest) (hgt : brkA < brk x.1) : w0 x = 0 := by
          dsimp only [w0]; split
          · next b h =>
            split_ifs with hb
            · subst hb; obtain ⟨j, hj⟩ := hcIdx_some h
              have := hj ▸ hbrkA_vert j; omega
            · rfl
          · rfl
        refine ⟨w0, fun x hx ↦ ?_, fun j _ ↦ hw0_a j, hw0_gt⟩
        have hbx : brk x.1 = maxBrk := by have := hbrk_le_max x.1; omega
        have hno_child (z : V) (hz : brk z = maxBrk) (i : V_rest) : par i.1 ≠ some (.inl z) :=
          fun hp ↦ by have := hpar_brk hp; have := hbrk_le_max i.1; omega
        cases hci : cIdx x.1 with
        | none =>
          rw [hArest_noncyc w0 hci]
          have hsum0 : (∑ i : V_rest, if par i.1 = some (.inl x.1) then w0 i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hp ↦ (hno_child x.1 hbx i hp).elim
          rw [hsum0]; dsimp only [w0]; split
          · next b h => rw [hci] at h; cases h
          · rw [mul_zero]
        | some b =>
          obtain ⟨j, hj⟩ := hcIdx_some hci
          have hx_eq : x = ⟨cVert b j, hcyc_in_rest b j⟩ := Subtype.ext hj.symm
          rw [hx_eq, hArest_cyc w0 b j]
          have hbr_b : brk (cVert b j) = maxBrk := hj.symm ▸ hbx
          have hsum0 : (∑ i : V_rest, if par i.1 = some (.inl (cVert b j)) then w0 i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦
              ite_eq_right_iff.mpr fun hp ↦ (hno_child _ hbr_b i hp).elim
          rw [hsum0, add_zero]
          by_cases hba : b = a
          · subst hba; rw [hw0_a j, hw0_a _, ← hζ_rec j]
          · have hw0_b (j' : Fin (cLen b)) : w0 ⟨cVert b j', hcyc_in_rest b j'⟩ = 0 := by
              dsimp only [w0]; split
              · next b' h =>
                have hbb' : b' = b := Option.some.inj ((hcIdx_vert b j').symm.trans h).symm
                subst hbb'; simp [hba]
              · rfl
            rw [hw0_b j, hw0_b _, mul_zero, mul_zero]
      | succ d ih =>
        obtain ⟨w_old, hw_eq, hw_a, hw_gt⟩ := ih
        let targetBrk : ℕ := maxBrk - (d + 1)
        let w_new : V_rest → ℂ := fun x ↦
          if brk x.1 = targetBrk then
            match h : cIdx x.1 with
            | none => lam⁻¹ * ∑ i : V_rest, if par i.1 = some (.inl x.1) then w_old i else 0
            | some b =>
              if hb : b = a then
                ζ (Fin.cast (congrArg cLen hb) (hcIdx_some h).choose)
              else
                let j := (hcIdx_some h).choose
                let rhs (j' : Fin (cLen b)) : ℂ :=
                  ∑ i : V_rest, if par i.1 = some (.inl (cVert b j')) then w_old i else 0
                (lam ^ cLen b - (cw b : ℂ) ^ cLen b)⁻¹ *
                  ∑ r : Fin (cLen b),
                    lam ^ (cLen b - 1 - r.1) * (cw b : ℂ) ^ r.1 *
                      rhs ⟨(j.1 + r.1) % cLen b, Nat.mod_lt _ (cPos b)⟩
          else w_old x
        have hw_same (x : V_rest) (hgt : targetBrk < brk x.1) : w_new x = w_old x := by
          dsimp only [w_new]; rw [ite_eq_right_iff.mpr fun heq ↦ (ne_of_gt hgt heq).elim]
        have hw_new_a (j : Fin L) (hjd : maxBrk - brk (cVert a j) ≤ d + 1) :
            w_new ⟨cVert a j, hcyc_in_rest a j⟩ = ζ j := by
          by_cases hgt : targetBrk < brk (cVert a j)
          · rw [hw_same _ hgt]; exact hw_a j (by omega)
          · have hbeq : brk (cVert a j) = targetBrk := by
              have := hbrk_le_max (cVert a j); omega
            dsimp only [w_new]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hbeq).elim]; split
            · next h => rw [hcIdx_vert a j] at h; cases h
            · next b h =>
              have hab : b = a := Option.some.inj ((hcIdx_vert a j).symm.trans h).symm
              subst hab; simp only [↓reduceDIte, Fin.cast_refl, id_eq]
              rw [hcVert_inj b (hcIdx_some h).choose_spec]
        have hw_new_gt (x : V_rest) (hgt : brkA < brk x.1) : w_new x = 0 := by
          dsimp only [w_new]; split_ifs with heq
          · split
            · next h =>
              have hsum0 :
                  (∑ i : V_rest, if par i.1 = some (.inl x.1) then w_old i else 0) = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by
                  split_ifs with hp
                  · exact hw_gt i (lt_trans hgt (hpar_brk hp))
                  · rfl
              simp [hsum0]
            · next b h =>
              split_ifs with hb
              · subst hb; obtain ⟨j, hj⟩ := hcIdx_some h
                have := hj ▸ hbrkA_vert j; omega
              · have hrhs0 (j' : Fin (cLen b)) :
                    (∑ i : V_rest, if par i.1 = some (.inl (cVert b j')) then w_old i else 0) =
                      0 :=
                  Finset.sum_eq_zero fun i _ ↦ by
                    split_ifs with hp
                    · have hbr' : brk (cVert b j') = brk x.1 := by
                        dsimp only [brk]; rw [hcIdx_vert, h]
                      exact hw_gt i (lt_trans hgt (hbr' ▸ hpar_brk hp))
                    · rfl
                simp [hrhs0]
          · exact hw_gt x hgt
        have hchild_eq (z : V) (hz : targetBrk ≤ brk z) :
            (∑ i : V_rest, if par i.1 = some (.inl z) then w_new i else 0) =
              ∑ i : V_rest, if par i.1 = some (.inl z) then w_old i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hp
          · exact hw_same i (lt_of_le_of_lt hz (hpar_brk hp))
          · rfl
        refine ⟨w_new, fun x hx ↦ ?_, hw_new_a, hw_new_gt⟩
        by_cases hgt : targetBrk < brk x.1
        · have hx_d : maxBrk - brk x.1 ≤ d := by omega
          rw [hw_same x hgt, ← hw_eq x hx_d]
          cases hci : cIdx x.1 with
          | none =>
            rw [hArest_noncyc w_new hci, hArest_noncyc w_old hci, hchild_eq x.1 (le_of_lt hgt)]
          | some b =>
            obtain ⟨j, hj⟩ := hcIdx_some hci
            have hx_eq : x = ⟨cVert b j, hcyc_in_rest b j⟩ := Subtype.ext hj.symm
            have hnxt_gt : targetBrk <
                brk (cVert b ⟨(j.1 + 1) % cLen b, Nat.mod_lt _ (cPos b)⟩) := by
              have hbe : brk (cVert b ⟨(j.1 + 1) % cLen b, Nat.mod_lt _ (cPos b)⟩) = brk x.1 := by
                dsimp only [brk]; rw [hcIdx_vert, hci]
              omega
            rw [hx_eq, hArest_cyc w_new b j, hArest_cyc w_old b j, hw_same _ hnxt_gt,
              hchild_eq (cVert b j) (hj ▸ le_of_lt hgt)]
        · have hbeq : brk x.1 = targetBrk := by have := hbrk_le_max x.1; omega
          cases hci : cIdx x.1 with
          | none =>
            rw [hArest_noncyc w_new hci, hchild_eq x.1 (le_of_eq hbeq.symm)]
            have hwx : w_new x =
                lam⁻¹ * ∑ i : V_rest, if par i.1 = some (.inl x.1) then w_old i else 0 := by
              dsimp only [w_new]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hbeq).elim]; split
              · rfl
              · next b h => rw [hci] at h; cases h
            rw [hwx, ← mul_assoc, mul_inv_cancel₀ hlam_nz, one_mul]
          | some b =>
            obtain ⟨j, hj⟩ := hcIdx_some hci
            have hx_eq : x = ⟨cVert b j, hcyc_in_rest b j⟩ := Subtype.ext hj.symm
            have hbr_b (j' : Fin (cLen b)) : brk (cVert b j') = targetBrk := by
              have hbe : brk (cVert b j') = brk x.1 := by dsimp only [brk]; rw [hcIdx_vert, hci]
              exact hbe.trans hbeq
            rw [hx_eq, hArest_cyc w_new b j, hchild_eq (cVert b j) (le_of_eq (hbr_b j).symm)]
            by_cases hba : b = a
            · subst hba
              have hsum0 :
                  (∑ i : V_rest, if par i.1 = some (.inl (cVert b j)) then w_old i else 0) = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by
                split_ifs with hp
                · exact hw_gt i (hbrkA_vert j ▸ hpar_brk hp)
                · rfl
              rw [hsum0, add_zero, hw_new_a j (by rw [hbr_b j]; omega),
                hw_new_a _ (by rw [hbr_b _]; omega), ← hζ_rec j]
            · have hden : lam ^ cLen b - (cw b : ℂ) ^ cLen b ≠ 0 := by
                intro h0
                have hpow : lam ^ cLen b = (cw b : ℂ) ^ cLen b := sub_eq_zero.mp h0
                have hn : ‖lam‖ ^ cLen b = (cw b) ^ cLen b := by
                  have h1 := congrArg norm hpow
                  simp only [norm_pow, Complex.norm_real,
                    Real.norm_of_nonneg (le_of_lt (hcw_pos b))] at h1
                  exact h1
                have heqc : cw a = cw b :=
                  hlam_norm ⟨a, k⟩ ▸ (pow_left_inj₀ (norm_nonneg lam) (le_of_lt (hcw_pos b))
                    (ne_of_gt (cPos b))).mp hn
                exact hba (Fin.ext (by
                  have : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := heqc
                  have : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
                  exact_mod_cast this.symm))
              let rhs (j' : Fin (cLen b)) : ℂ :=
                ∑ i : V_rest, if par i.1 = some (.inl (cVert b j')) then w_old i else 0
              have hw_b (j' : Fin (cLen b)) : w_new ⟨cVert b j', hcyc_in_rest b j'⟩ =
                  (lam ^ cLen b - (cw b : ℂ) ^ cLen b)⁻¹ *
                    ∑ r : Fin (cLen b), lam ^ (cLen b - 1 - r.1) * (cw b : ℂ) ^ r.1 *
                      rhs ⟨(j'.1 + r.1) % cLen b, Nat.mod_lt _ (cPos b)⟩ := by
                dsimp only [w_new]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hbr_b j')).elim]; split
                · next h => rw [hcIdx_vert b j'] at h; cases h
                · next b' h =>
                  have hbb' : b' = b := Option.some.inj ((hcIdx_vert b j').symm.trans h).symm
                  subst hbb'; rw [dite_eq_right hba]
                  have hj' : (hcIdx_some h).choose = j' := hcVert_inj b' (hcIdx_some h).choose_spec
                  simp only [hj', rhs]
              have htel := cycle_telescoping_eq (cPos b) hden rhs j
              rw [hw_b j, hw_b _]
              dsimp only [rhs] at htel ⊢
              linear_combination -htel
    obtain ⟨w, hw_eig, hw_a, _⟩ := hbuild_w maxBrk
    refine ⟨w, ?_, _root_.funext fun x ↦ hw_eig x (Nat.sub_le _ _)⟩
    intro h0
    have h1 := hw_a ⟨0, hL⟩ (Nat.sub_le _ _)
    rw [h0] at h1
    have hζ0 : ζ ⟨0, hL⟩ = 1 := by simp [ζ]
    rw [hζ0] at h1; exact zero_ne_one h1
  -- Step 5: Dimension count via independent generalized eigenspaces of `A_rest_ℂᵀ`.
  let eCyc : CycIdx ≃ cycSet C :=
    Equiv.ofBijective
      (fun p ↦ ⟨cVert p.1 p.2, (hcyc_iff (cVert p.1 p.2)).mpr (by rw [hcIdx_vert]; rfl)⟩)
      ⟨fun ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h ↦ by
          have hv : cVert a₁ j₁ = cVert a₂ j₂ := congrArg Subtype.val h
          have ha : a₁ = a₂ := Option.some.inj ((hcIdx_vert a₁ j₁).symm.trans
            (hv ▸ hcIdx_vert a₂ j₂))
          subst ha; exact Sigma.ext rfl (heq_of_eq (hcVert_inj a₁ hv)),
        fun ⟨v, hv⟩ ↦ by
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hcyc_iff v).mp hv)
          obtain ⟨j, hj⟩ := hcIdx_some ha
          exact ⟨⟨a, j⟩, Subtype.ext hj⟩⟩
  let idxMap : Option CycIdx → ℂ := fun o ↦ match o with | none => 0 | some p => lamOf p
  have hidx_inj : Function.Injective idxMap := by
    rintro (rfl | p₁) (rfl | p₂) h
    · rfl
    · exact (hlam_ne_zero p₂ h.symm).elim
    · exact (hlam_ne_zero p₁ h).elim
    · exact congrArg some (hlam_inj h)
  have hindep : iSupIndep (fun o : Option CycIdx ↦
      Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (idxMap o)) :=
    (Module.End.independent_maxGenEigenspace A_rest_ℂᵀ.mulVecLin).comp hidx_inj
  have hfin_le : ∑ o : Option CycIdx,
      Module.finrank ℂ (Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (idxMap o)) ≤
        Fintype.card V_rest := by
    rw [← TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
    simpa [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (⨆ o : Option CycIdx,
        Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (idxMap o))
  have hfin_ge_one (p : CycIdx) :
      1 ≤ Module.finrank ℂ (Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (lamOf p)) := by
    obtain ⟨w, hw_ne, hw_eig⟩ := heig_exists p
    have hw_mem : w ∈ Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (lamOf p) :=
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hw_eig)
    have hpos :
        0 < Module.finrank ℂ (Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (lamOf p)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨w, hw_mem⟩, fun h ↦ hw_ne (congrArg Subtype.val h)⟩
    omega
  have hfin_rest0 :
      Module.finrank ℂ (Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin 0) + (cycSet C).card ≤
        Fintype.card V_rest := by
    rw [Fintype.sum_option] at hfin_le
    have hcyc_card : (cycSet C).card = ∑ _ : CycIdx, (1 : ℕ) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        ← Fintype.card_coe (cycSet C), Fintype.card_congr eCyc]
    have hsum_ge : (cycSet C).card ≤
        ∑ p : CycIdx, Module.finrank ℂ
          (Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin (lamOf p)) := by
      rw [hcyc_card]; exact Finset.sum_le_sum fun p _ ↦ hfin_ge_one p
    dsimp only [idxMap] at hfin_le; omega
  -- Restriction `res : (V → ℂ) →ₗ[ℂ] (V_rest → ℂ)` commutes with `Aℂᵀ` and is injective on unobs.
  let res : (V → ℂ) →ₗ[ℂ] (V_rest → ℂ) :=
    { toFun := fun v x ↦ v x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_comm (v : V → ℂ) : res (Aℂᵀ *ᵥ v) = A_rest_ℂᵀ *ᵥ (res v) := by
    ext x; dsimp only [res, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Aℂ, A_rest_ℂ, A_rest,
      Matrix.map_apply, Matrix.submatrix_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : V ↦ i ∈ stemSet C)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : V ↦ i ∈ stemSet C), φ (A i x.1) * v i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hA_stem_zero ⟨i, (Finset.mem_filter.mp hi).2⟩ x, map_zero, zero_mul]
    rw [hzero, zero_add]
    exact (Finset.sum_bij (fun (i : V_rest) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hres_pow (k : ℕ) (v : V → ℂ) :
      res (((Aℂᵀ.mulVecLin) ^ k) v) = ((A_rest_ℂᵀ.mulVecLin) ^ k) (res v) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change res (Aℂᵀ *ᵥ ((Aℂᵀ.mulVecLin ^ k) v)) =
        A_rest_ℂᵀ *ᵥ ((A_rest_ℂᵀ.mulVecLin ^ k) (res v))
      rw [hres_comm, ih]
  have hres_maps_gen0 (v : V → ℂ) (hv : v ∈ Module.End.maxGenEigenspace Aℂᵀ.mulVecLin 0) :
      res v ∈ Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin 0 := by
    rw [Module.End.mem_maxGenEigenspace] at hv ⊢
    obtain ⟨k, hk⟩ := hv; refine ⟨k, ?_⟩
    simp only [zero_smul, sub_zero] at hk ⊢
    rw [← hres_pow k v, hk, map_zero]
  have hres_inj_unobs : ∀ v ∈ Matrix.unobservableSubmodule Aℂᵀ Bℂᵀ, res v = 0 → v = 0 := by
    intro v hv hrv
    let A_stem_ℂ : Matrix V_stem V_stem ℂ := A_stem.map φ
    let B_stem_ℂ : Matrix V_stem U ℂ := B_stem.map φ
    have hctrl_ℂ : Matrix.IsControllable A_stem_ℂ B_stem_ℂ :=
      (Matrix.isControllable_map_iff φ A_stem B_stem).mpr hctrl_stem
    have hunobs_bot : Matrix.unobservableSubmodule A_stem_ℂᵀ B_stem_ℂᵀ = ⊥ :=
      (Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot A_stem_ℂᵀ B_stem_ℂᵀ).mp
        ((Matrix.observabilityRank_eq_card_iff_isObservable A_stem_ℂᵀ B_stem_ℂᵀ).mpr
          (Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl_ℂ))
    have hAv_stem (k : ℕ) : ∀ w : V → ℂ, res w = 0 →
        res ((Aℂᵀ ^ k) *ᵥ w) = 0 ∧
        (fun i : V_stem ↦ ((Aℂᵀ ^ k) *ᵥ w) i.1) = (A_stem_ℂᵀ ^ k) *ᵥ (fun i : V_stem ↦ w i.1) := by
      intro w hw; induction k with
      | zero => simp [hw]
      | succ k ih =>
        have hstep1 : res ((Aℂᵀ ^ (k + 1)) *ᵥ w) = 0 := by
          rw [pow_succ', ← Matrix.mulVec_mulVec, hres_comm, ih.1, Matrix.mulVec_zero]
        refine ⟨hstep1, ?_⟩
        ext i; rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
        change ∑ j : V, Aℂᵀ i.1 j * ((Aℂᵀ ^ k) *ᵥ w) j =
          ∑ j : V_stem, A_stem_ℂᵀ i j * ((A_stem_ℂᵀ ^ k) *ᵥ (fun r : V_stem ↦ w r.1)) j
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j ∈ stemSet C)]
        have hzero : (∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ stemSet C),
            Aℂᵀ i.1 j * ((Aℂᵀ ^ k) *ᵥ w) j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjr : j ∉ stemSet C := (Finset.mem_filter.mp hj).2
            have hwj : ((Aℂᵀ ^ k) *ᵥ w) j = 0 := congrFun ih.1 ⟨j, hjr⟩
            rw [hwj, mul_zero]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun (j : V_stem) _ ↦ j.1)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          fun j _ ↦ ?_).symm
        have hkj := congrFun ih.2 j
        simp only [Aℂ, A_stem_ℂ, A_stem, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.submatrix_apply]
        rw [hkj]
    have hvs_mem : (fun i : V_stem ↦ v i.1) ∈ Matrix.unobservableSubmodule A_stem_ℂᵀ B_stem_ℂᵀ := by
      rw [Matrix.mem_unobservableSubmodule_iff] at hv ⊢
      intro k; ext s
      have hks := congrFun (hv k) s
      rw [← Matrix.mulVec_mulVec] at hks ⊢
      change (∑ j : V, Bℂᵀ s j * ((Aℂᵀ ^ k) *ᵥ v) j) = 0 at hks
      change (∑ j : V_stem, B_stem_ℂᵀ s j *
        ((A_stem_ℂᵀ ^ k) *ᵥ (fun r : V_stem ↦ v r.1)) j) = 0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j ∈ stemSet C)] at hks
      have hzero : (∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ stemSet C),
          Bℂᵀ s j * ((Aℂᵀ ^ k) *ᵥ v) j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hwj : ((Aℂᵀ ^ k) *ᵥ v) j = 0 :=
            congrFun (hAv_stem k v hrv).1 ⟨j, (Finset.mem_filter.mp hj).2⟩
          rw [hwj, mul_zero]
      rw [hzero, add_zero] at hks
      have hsum_stem :
          (∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∈ stemSet C), Bℂᵀ s j * ((Aℂᵀ ^ k) *ᵥ v) j) =
            ∑ j : V_stem, Bℂᵀ s j.1 * ((Aℂᵀ ^ k) *ᵥ v) j.1 :=
        (Finset.sum_bij (fun (j : V_stem) _ ↦ j.1)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hsum_stem] at hks
      rw [← hks]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Bℂ, B_stem_ℂ, B_stem, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.submatrix_apply, id_eq]
      rw [(congrFun (hAv_stem k v hrv).2 j).symm]
    rw [hunobs_bot, Submodule.mem_bot] at hvs_mem
    ext x; by_cases hx : x ∈ stemSet C
    · exact congrFun hvs_mem ⟨x, hx⟩
    · exact congrFun hrv ⟨x, hx⟩
  have hunobs_le_prim0 :
      Matrix.unobservableSubmodule Aℂᵀ Bℂᵀ ≤ primaryUncontrollableSubspace Aℂ Bℂ 0 := by
    rw [unobservableSubmodule_eq_iSup_primaryUncontrollableSubspace Aℂ Bℂ]
    refine iSup₂_le fun μ _ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ; exact le_rfl
    · rw [hprim_bot μ hμ]; exact bot_le
  have hfin_unobs_le :
      Module.finrank ℂ (Matrix.unobservableSubmodule Aℂᵀ Bℂᵀ) ≤
        Module.finrank ℂ (Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin 0) := by
    let f : Matrix.unobservableSubmodule Aℂᵀ Bℂᵀ →ₗ[ℂ]
        Module.End.maxGenEigenspace A_rest_ℂᵀ.mulVecLin 0 :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨res v, hres_maps_gen0 v ((Submodule.mem_inf.mp (by
            rw [← primaryUncontrollableSubspace_eq_inf_maxGenEigenspace]
            exact hunobs_le_prim0 hv)).2)⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add res _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul res _ _) }
    have hfinj : Function.Injective f := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ by
      have hsub : res (v₁ - v₂) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val heq
      exact Subtype.ext (sub_eq_zero.mp (hres_inj_unobs (v₁ - v₂) (sub_mem hv₁ hv₂) hsub))
    exact LinearMap.finrank_le_finrank_of_injective hfinj
  have hrank_ℂ : Matrix.controllabilityRank A B = Matrix.observabilityRank Aℂᵀ Bℂᵀ := by
    rw [Matrix.controllabilityRank_eq_rank, Matrix.observabilityRank_eq_rank,
      ← Matrix.transpose_controllabilityMatrix, Matrix.rank_transpose]
    have hcm : Matrix.controllabilityMatrix Aℂ Bℂ = (Matrix.controllabilityMatrix A B).map φ := by
      simpa [Aℂ, Bℂ] using Matrix.controllabilityMatrix_map φ A B
    rw [hcm, Matrix.rank_map]
  have hsum_V : (stemSet C).card + Fintype.card V_rest = Fintype.card V := by
    have h1 : Fintype.card V_rest = (Finset.univ.filter (fun v : V ↦ v ∉ stemSet C)).card :=
      Fintype.card_subtype _
    have h2 : (stemSet C).card = (Finset.univ.filter (fun v : V ↦ v ∈ stemSet C)).card := by
      simp
    rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hZ_sub : Z ⊆ stemSet C ∪ cycSet C := by
    intro v hv; obtain ⟨P, hP, hvP⟩ := hcov v hv
    rcases List.mem_append.mp hP with hS | hQ
    · exact Finset.mem_union_left _ (mem_stemSet_iff.mpr ⟨P, hS, hvP⟩)
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hQ
      exact Finset.mem_union_right _ (mem_cycSet_iff.mpr ⟨⟨a, ha⟩, hvP⟩)
  have hZ_le : Z.card ≤ (stemSet C).card + (cycSet C).card := by
    calc Z.card ≤ (stemSet C ∪ cycSet C).card := Finset.card_le_card hZ_sub
      _ = (stemSet C).card + (cycSet C).card :=
          Finset.card_union_of_disjoint (disjoint_stemSet_cycSet hdisj)
  have hobs_sum := Matrix.finrank_unobservableSubmodule_add_observabilityRank Aℂᵀ Bℂᵀ
  have hZ_le_rank : Z.card ≤ Matrix.controllabilityRank A B := by rw [hrank_ℂ]; omega
  exact hZ_le_rank.trans (sys.controllabilityRank_le_genericControllabilityDim hAB)

/-- Hosoe's generic controllability dimension theorem: under input-accessibility, the generic
controllability dimension equals the maximum size of a state subset covered by vertex-disjoint
stems and elementary cycles in `sys.systemDigraph`. -/
theorem StructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize
    {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible) :
    sys.genericControllabilityDim = sys.maxDisjointCoverSize :=
  le_antisymm sys.genericControllabilityDim_le_maxDisjointCoverSize
    (sys.maxDisjointCoverSize_le_genericControllabilityDim hacc)

/-- Under input-accessibility, `sys` is structurally controllable if and only if its system
digraph admits a valid vertex-disjoint stem-cycle cover spanning all state nodes. -/
theorem StructuredSystem.isStructurallyControllable_iff_exists_cover
    {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible) :
    sys.IsStructurallyControllable ↔
      ∃ C : StemCycleCover V U,
        C.IsValidIn sys.systemDigraph ∧ C.IsVertexDisjoint ∧ C.CoversAllStates := by
  rw [sys.isStructurallyControllable_iff_genericControllabilityDim_eq,
    sys.genericControllabilityDim_eq_maxDisjointCoverSize hacc]
  constructor
  · intro hmax
    obtain ⟨Z, ⟨C, hval, hdisj, hcov⟩, hZcard⟩ := sys.exists_disjointCoverable_card_eq
    have hZuniv : Z = Finset.univ := Finset.eq_univ_of_card Z (hZcard.trans hmax)
    exact ⟨C, hval, hdisj, fun v ↦ hcov v (hZuniv ▸ Finset.mem_univ v)⟩
  · rintro ⟨C, hval, hdisj, hcov⟩
    apply le_antisymm sys.maxDisjointCoverSize_le_card
    have hdisj_univ : sys.IsDisjointCoverable Finset.univ :=
      ⟨C, hval, hdisj, fun v _ ↦ hcov v⟩
    simpa [Finset.card_univ] using sys.card_le_maxDisjointCoverSize hdisj_univ

end LowerBound

end Papers.arxiv_2504_17417
