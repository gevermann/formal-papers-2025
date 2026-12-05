module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.FormulaBuilder
public import Papers.arxiv_2509_11322.PlanarCollarAndGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Read-Once Planar Circuit vs. Formula Separation for `∑ x_i^n`

Proves `Lemma lemma:easy` (`ro-planar-circuits.tex:125-133`, `intro.tex:91`): the polynomial
`f_n = ∑_{i=1}^n x_i^n` is computable by a read-once planar circuit of size `O(n log n)` while
every arithmetic formula computing `f_n` has size at least `n²`.

## Main results

* `sum_powers_ro_planar_upper`: `C_p^r(∑ x_i^n) ≤ 3 * n * (Nat.log 2 n + 3) + 1`.
* `sum_powers_formula_lower`: `n ^ 2 ≤ L(∑ x_i^n)`.
* `sum_powers_ro_planar_vs_formula`: combined separation for `∑ x_i^n`.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Finset

/-! ### 6. `Lemma lemma:easy` (`ro-planar-circuits.tex:125-133`): `∑ x_i^n` -/

section SumPowersSeparation

/-! #### Grid Parameters and Explicit Read-Once Planar Circuit for `∑ x_i^n` -/

private abbrev spL (n : ℕ) : ℕ := Nat.log 2 n + 1
private abbrev spR (n : ℕ) : ℕ := spL n + 2
private abbrev spC (n : ℕ) : ℕ := 3 * n
private abbrev spSz (n : ℕ) : ℕ := spR n * spC n

private def spPerm (n r c : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ spL n then
    let i := c / 3; let m := c % 3
    if m = 0 then 3 * i + 1 else if m = 1 then 3 * i else 3 * i + 2
  else c

private lemma spPerm_lt {n r c : ℕ} (hc : c < spC n) : spPerm n r c < spC n := by
  dsimp only [spPerm, spC] at *; split_ifs <;> omega

private lemma spPerm_inv {n r c : ℕ} : spPerm n r (spPerm n r c) = c := by
  dsimp only [spPerm]; split_ifs <;> omega

private lemma spDiv_lt {n : ℕ} (v : Fin (spSz n)) : v.val / spC n < spL n + 2 :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact v.isLt)

private lemma spRc_div {n r c : ℕ} (hn : 0 < n) (hc : c < spC n) :
    (r * spC n + c) / spC n = r := by
  have hC : 0 < spC n := by dsimp [spC]; omega
  rw [mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hc, add_zero]

private lemma spRc_mod {n r c : ℕ} (hc : c < spC n) : (r * spC n + c) % spC n = c := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private def spGridPt {n : ℕ} (hn : 0 < n) (v : Fin (spSz n)) : Fin (spSz n) :=
  ⟨(v.val / spC n) * spC n + spPerm n (v.val / spC n) (v.val % spC n), by
    have hC : 0 < spC n := by dsimp [spC]; omega
    have h1 : v.val / spC n < spL n + 2 := spDiv_lt v
    have h2 : spPerm n (v.val / spC n) (v.val % spC n) < spC n :=
      spPerm_lt (Nat.mod_lt _ hC)
    dsimp [spSz, spR]; nlinarith⟩

private def spGateOf {n : ℕ} (r c : ℕ) (hr : r < spL n + 2) (hc : c < spC n) : Fin (spSz n) :=
  ⟨r * spC n + spPerm n r c, by
    have h2 := spPerm_lt (r := r) hc
    dsimp [spSz, spR]; nlinarith⟩

private lemma spGridPt_gateOf {n : ℕ} (hn : 0 < n) {r c : ℕ} {hr : r < spL n + 2}
    {hc : c < spC n} :
    spGridPt hn (spGateOf r c hr hc) = ⟨r * spC n + c, by dsimp [spSz, spR]; nlinarith⟩ := by
  have h2 := spPerm_lt (r := r) hc
  have hdiv : (r * spC n + spPerm n r c) / spC n = r := spRc_div hn h2
  have hmod : (r * spC n + spPerm n r c) % spC n = spPerm n r c := spRc_mod h2
  apply Fin.ext; dsimp [spGridPt, spGateOf]; rw [hdiv, hmod, spPerm_inv]

private lemma spGridPt_injective {n : ℕ} (hn : 0 < n) : Function.Injective (spGridPt hn) := by
  have hC : 0 < spC n := by dsimp [spC]; omega
  intro a b hab
  have ha2 := spPerm_lt (r := a.val / spC n) (Nat.mod_lt a.val hC)
  have hb2 := spPerm_lt (r := b.val / spC n) (Nat.mod_lt b.val hC)
  have hv := congrArg Fin.val hab; dsimp [spGridPt] at hv
  have hdiv : a.val / spC n = b.val / spC n := by
    have h1 := congrArg (· / spC n) hv
    rwa [spRc_div hn ha2, spRc_div hn hb2] at h1
  have hmod : spPerm n (a.val / spC n) (a.val % spC n) =
      spPerm n (b.val / spC n) (b.val % spC n) := by
    have h1 := congrArg (· % spC n) hv
    rwa [spRc_mod ha2, spRc_mod hb2] at h1
  rw [hdiv] at hmod
  have hmod' : a.val % spC n = b.val % spC n := by
    have := congrArg (spPerm n (b.val / spC n)) hmod
    rwa [spPerm_inv, spPerm_inv] at this
  exact Fin.ext (by
    have ha := Nat.div_add_mod a.val (spC n)
    have hb := Nat.div_add_mod b.val (spC n)
    rw [hdiv, hmod'] at ha; linarith)

private lemma spGateOf_rc {n : ℕ} (hn : 0 < n) (r c : ℕ) (hr : r < spL n + 2) (hc : c < spC n) :
    (spGateOf r c hr hc).val / spC n = r ∧
    spPerm n ((spGateOf r c hr hc).val / spC n) ((spGateOf r c hr hc).val % spC n) = c := by
  have hp := spPerm_lt (r := r) hc
  have hd : (spGateOf r c hr hc).val / spC n = r := spRc_div hn hp
  have hm : (spGateOf r c hr hc).val % spC n = spPerm n r c := spRc_mod hp
  rw [hd, hm, spPerm_inv]; exact ⟨rfl, rfl⟩

private lemma spGateOf_ne_of_col_ne {n : ℕ} (hn : 0 < n) (r c₁ c₂ : ℕ) (hr : r < spL n + 2)
    (h1 : c₁ < spC n) (h2 : c₂ < spC n) (hne : c₁ ≠ c₂) :
    spGateOf r c₁ hr h1 ≠ spGateOf r c₂ hr h2 := fun heq => by
  have := congrArg (spGridPt hn) heq
  rw [spGridPt_gateOf hn, spGridPt_gateOf hn] at this
  have hv := congrArg Fin.val this; dsimp at hv; omega

private noncomputable def spCircuit (F : Type*) [Field F] (n : ℕ) (hn : 0 < n) :
    ArithCircuit F (Fin n) := by
  classical
  have hC : 0 < spC n := by dsimp [spC]; omega
  exact
    { size := spSz n
      gate := fun v =>
        let r := v.val / spC n
        let c := spPerm n r (v.val % spC n)
        let i := c / 3; let m := c % 3
        if r = 0 then
          if m = 0 then .var ⟨i, by
            have hlt := spPerm_lt (r := r) (Nat.mod_lt v.val hC)
            change c < spC n at hlt; dsimp [spC] at hlt; dsimp [i]; omega⟩
          else if m = 1 then .add
          else .const 1
        else if r ≤ spL n then
          if m = 0 then .add
          else if m = 1 then .mul
          else if n.testBit (r - 1) then .mul else .add
        else .add
      inEdges := fun v =>
        let r := v.val / spC n
        let c := spPerm n r (v.val % spC n)
        let m := c % 3
        have hr : r < spL n + 2 := spDiv_lt v
        have hc : c < spC n := spPerm_lt (Nat.mod_lt _ hC)
        have hr1 : r - 1 < spL n + 2 := (Nat.sub_le r 1).trans_lt hr
        have hc1 : c - 1 < spC n := (Nat.sub_le c 1).trans_lt hc
        if h0 : r = 0 then
          if m = 0 then ∅
          else if m = 1 then {spGateOf 0 (c - 1) (by omega) hc1}
          else ∅
        else if hL : r ≤ spL n then
          if hm0 : m = 0 then
            {spGateOf r (c + 1) hr (by dsimp [spC, m] at hc hm0 ⊢; omega)}
          else if m = 1 then
            {spGateOf (r - 1) (c - 1) hr1 hc1,
             spGateOf (r - 1) c hr1 hc}
          else if n.testBit (r - 1) then
            {spGateOf (r - 1) (c - 1) hr1 hc1,
             spGateOf (r - 1) c hr1 hc}
          else {spGateOf (r - 1) c hr1 hc}
        else
          if c < 2 then ∅
          else if c = 2 then {spGateOf (spL n) 2 (by omega) (by dsimp [spC]; omega)}
          else if m = 2 then
            {spGateOf r (c - 1) hr hc1, spGateOf (spL n) c (by omega) hc}
          else {spGateOf r (c - 1) hr hc1}
      wireWeight := fun _ _ => 1
      acyclic := fun v u hu => by
        dsimp only at hu
        have hv_eq : v.val = (v.val / spC n) * spC n + v.val % spC n := by
          rw [mul_comm]; exact (Nat.div_add_mod v.val (spC n)).symm
        have hmod : v.val % spC n < spC n := Nat.mod_lt _ hC
        have hdiv : v.val / spC n < spL n + 2 := spDiv_lt v
        have hrow_lt : ∀ {r1 c1} (hr1 : r1 < spL n + 2) (hc1 : c1 < spC n),
            r1 < v.val / spC n → spGateOf r1 c1 hr1 hc1 < v := by
          intro r1 c1 hr1 hc1 hlt
          refine Fin.lt_def.mpr ?_
          dsimp only [spGateOf]
          have h1 : spPerm n r1 c1 < spC n := spPerm_lt hc1
          have h2 : (r1 + 1) * spC n ≤ (v.val / spC n) * spC n := Nat.mul_le_mul_right (spC n) hlt
          rw [add_mul, one_mul] at h2; omega
        have hsame_lt : ∀ c1 (hr1 : v.val / spC n < spL n + 2) (hc1 : c1 < spC n),
            spPerm n (v.val / spC n) c1 < v.val % spC n →
            spGateOf (v.val / spC n) c1 hr1 hc1 < v := fun c1 hr1 hc1 hlt =>
          Fin.lt_def.mpr (by dsimp only [spGateOf]; omega)
        split_ifs at hu with h0 hm0 hm1 hL hm0' hm1' hbit hc2 hc2eq hm2'
        · exact (Finset.notMem_empty _ hu).elim
        · rw [Finset.mem_singleton.mp hu]
          have hpc0 : ∀ x, spPerm n (v.val / spC n) x = x := fun x => by
            dsimp only [spPerm]; exact ite_eq_right (by rw [h0]; omega)
          have hc_eq : spPerm n (v.val / spC n) (v.val % spC n) = v.val % spC n := hpc0 _
          have hpos : 0 < v.val % spC n := by rw [hc_eq] at hm0; omega
          have hprev : spGateOf 0 (spPerm n (v.val / spC n) (v.val % spC n) - 1) (by omega)
              (by omega) = spGateOf (v.val / spC n) (v.val % spC n - 1) hdiv (by omega) := by
            apply Fin.ext; dsimp only [spGateOf]; rw [hc_eq, h0]
          rw [hprev]
          exact hsame_lt _ hdiv (by omega) (by rw [hpc0]; omega)
        · exact (Finset.notMem_empty _ hu).elim
        · rw [Finset.mem_singleton.mp hu]
          have hrpos : 1 ≤ v.val / spC n := Nat.pos_of_ne_zero h0
          refine hsame_lt _ hdiv (by
            have hcl := spPerm_lt (r := v.val / spC n) hmod
            have hC3 : spC n = 3 * n := rfl
            omega) ?_
          have hinv : spPerm n (v.val / spC n) (spPerm n (v.val / spC n) (v.val % spC n)) =
              v.val % spC n := spPerm_inv
          have hpc : ∀ x, spPerm n (v.val / spC n) x =
              if x % 3 = 0 then 3 * (x / 3) + 1
              else if x % 3 = 1 then 3 * (x / 3) else 3 * (x / 3) + 2 := fun x => by
            dsimp only [spPerm]; exact ite_eq_left ⟨hrpos, hL⟩
          rw [hpc] at hinv ⊢
          split_ifs at hinv ⊢ <;> omega
        · have hrlt : v.val / spC n - 1 < v.val / spC n :=
            Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
          have hpc_lt : spPerm n (v.val / spC n) (v.val % spC n) < spC n := spPerm_lt hmod
          rcases Finset.mem_insert.mp hu with rfl | h'
          · exact hrow_lt (by omega) (by omega) hrlt
          · rw [Finset.mem_singleton.mp h']; exact hrow_lt (by omega) hpc_lt hrlt
        · have hrlt : v.val / spC n - 1 < v.val / spC n :=
            Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
          have hpc_lt : spPerm n (v.val / spC n) (v.val % spC n) < spC n := spPerm_lt hmod
          rcases Finset.mem_insert.mp hu with rfl | h'
          · exact hrow_lt (by omega) (by omega) hrlt
          · rw [Finset.mem_singleton.mp h']; exact hrow_lt (by omega) hpc_lt hrlt
        · rw [Finset.mem_singleton.mp hu]
          have hrlt : v.val / spC n - 1 < v.val / spC n :=
            Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
          exact hrow_lt (by omega) (spPerm_lt hmod) hrlt
        · exact (Finset.notMem_empty _ hu).elim
        · rw [Finset.mem_singleton.mp hu]
          exact hrow_lt (by omega) (by dsimp [spC]; omega) (Nat.lt_of_not_le hL)
        · rcases Finset.mem_insert.mp hu with rfl | h'
          · have hpcL : ∀ x, spPerm n (v.val / spC n) x = x := fun x => by
              dsimp only [spPerm]; exact ite_eq_right (fun h => hL h.2)
            have hc_eq : spPerm n (v.val / spC n) (v.val % spC n) = v.val % spC n := hpcL _
            refine hsame_lt _ hdiv (by omega) ?_
            rw [hpcL, hc_eq]; rw [hc_eq] at hc2; omega
          · rw [Finset.mem_singleton.mp h']
            exact hrow_lt (by omega) (spPerm_lt hmod) (Nat.lt_of_not_le hL)
        · rw [Finset.mem_singleton.mp hu]
          have hpcL : ∀ x, spPerm n (v.val / spC n) x = x := fun x => by
            dsimp only [spPerm]; exact ite_eq_right (fun h => hL h.2)
          have hc_eq : spPerm n (v.val / spC n) (v.val % spC n) = v.val % spC n := hpcL _
          refine hsame_lt _ hdiv (by omega) ?_
          rw [hpcL, hc_eq]; rw [hc_eq] at hc2; omega
      input_inEdges_empty := fun v hv => by
        dsimp only at hv ⊢
        split_ifs at hv ⊢ <;> first | rfl | (rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h) }

section SumPowersEval

variable {F : Type*} [Field F]

private lemma spCircuit_isFanInTwo_planar_readOnce (n : ℕ) (hn : 0 < n) :
    (spCircuit F n hn).IsFanInTwo ∧ (spCircuit F n hn).IsPlanar ∧
      (spCircuit F n hn).IsReadOnce := by
  classical
  have hC : 0 < spC n := by dsimp [spC]; omega
  refine ⟨?_, ?_, ?_⟩
  · exact ((spCircuit F n hn).isFanInTwo_iff).mpr fun v => by
      dsimp only [spCircuit]; split_ifs <;> first | simp | exact Finset.card_le_two
  · rw [(spCircuit F n hn).isPlanar_iff]
    let emb : Fin (spCircuit F n hn).size ↪ Fin (spR n * spC n) :=
      ⟨spGridPt hn, spGridPt_injective hn⟩
    refine isPlanarGraph_of_emb emb (fun a b hab => ?_) (isPlanarGraph_triGrid (spR n) (spC n))
    have hstep_adj : ∀ r1 c1 r2 c2 (h1 : r1 < spR n) (h2 : c1 < spC n) (h3 : r2 < spR n)
        (h4 : c2 < spC n),
        ((r2 = r1 ∧ c2 = c1 + 1) ∨ (r2 = r1 + 1 ∧ c2 = c1) ∨ (r2 = r1 + 1 ∧ c2 = c1 + 1)) →
        (triGrid (spR n) (spC n)).Adj ⟨r1 * spC n + c1, by nlinarith⟩
          ⟨r2 * spC n + c2, by nlinarith⟩ := by
      intro r1 c1 r2 c2 h1 h2 h3 h4 hst
      apply triGrid_adj_of_step
      rw [triGridStep_iff]
      refine ⟨by omega, ?_⟩
      rw [spRc_div hn h2, spRc_mod h2, spRc_div hn h4, spRc_mod h4]
      exact hst
    have hdir : ∀ u v : Fin (spSz n), u ∈ (spCircuit F n hn).inEdges v →
        (triGrid (spR n) (spC n)).Adj (spGridPt hn u) (spGridPt hn v) := by
      intro u v huv
      let rv := v.val / spC n
      let cv := spPerm n rv (v.val % spC n)
      have hr : rv < spL n + 2 := spDiv_lt v
      have hc : cv < spC n := spPerm_lt (Nat.mod_lt _ hC)
      have hr1 : rv - 1 < spL n + 2 := (Nat.sub_le rv 1).trans_lt hr
      have hcv1 : cv - 1 < spC n := (Nat.sub_le cv 1).trans_lt hc
      have hC3 : spC n = 3 * n := rfl
      have hR2 : spR n = spL n + 2 := rfl
      have hgv : spGridPt hn v = ⟨rv * spC n + cv, by
          have : rv + 1 ≤ spR n := hr; dsimp [spSz]; nlinarith⟩ := rfl
      have hgate_adj : ∀ r1 c1 (h1 : r1 < spL n + 2) (h2 : c1 < spC n),
          ((rv = r1 ∧ cv = c1 + 1) ∨ (rv = r1 + 1 ∧ cv = c1) ∨ (rv = r1 + 1 ∧ cv = c1 + 1)) →
          (triGrid (spR n) (spC n)).Adj (spGridPt hn (spGateOf r1 c1 h1 h2)) (spGridPt hn v) := by
        intro r1 c1 h1 h2 hst
        rw [spGridPt_gateOf hn, hgv]
        exact hstep_adj r1 c1 rv cv h1 h2 hr hc hst
      have hgate_adj_symm : ∀ r1 c1 (h1 : r1 < spL n + 2) (h2 : c1 < spC n),
          ((r1 = rv ∧ c1 = cv + 1) ∨ (r1 = rv + 1 ∧ c1 = cv) ∨ (r1 = rv + 1 ∧ c1 = cv + 1)) →
          (triGrid (spR n) (spC n)).Adj (spGridPt hn (spGateOf r1 c1 h1 h2)) (spGridPt hn v) := by
        intro r1 c1 h1 h2 hst
        rw [spGridPt_gateOf hn, hgv]
        exact (hstep_adj rv cv r1 c1 hr hc h1 h2 hst).symm
      dsimp only [spCircuit] at huv
      change u ∈ (if h0 : rv = 0 then
          if cv % 3 = 0 then ∅
          else if cv % 3 = 1 then {spGateOf 0 (cv - 1) (by omega) hcv1}
          else ∅
        else if hL : rv ≤ spL n then
          if hm0 : cv % 3 = 0 then
            {spGateOf rv (cv + 1) hr (by omega)}
          else if cv % 3 = 1 then
            {spGateOf (rv - 1) (cv - 1) hr1 hcv1,
             spGateOf (rv - 1) cv hr1 hc}
          else if n.testBit (rv - 1) then
            {spGateOf (rv - 1) (cv - 1) hr1 hcv1,
             spGateOf (rv - 1) cv hr1 hc}
          else {spGateOf (rv - 1) cv hr1 hc}
        else
          if cv < 2 then ∅
          else if cv = 2 then {spGateOf (spL n) 2 (by omega) (by omega)}
          else if cv % 3 = 2 then
            {spGateOf rv (cv - 1) hr hcv1, spGateOf (spL n) cv (by omega) hc}
          else {spGateOf rv (cv - 1) hr hcv1}) at huv
      split_ifs at huv with h0 hm0 hm1 hL hm0' hm1' hbit hc2 hc2eq hm2'
      · exact (Finset.notMem_empty _ huv).elim
      · rw [Finset.mem_singleton.mp huv]
        exact hgate_adj 0 (cv - 1) (by omega) hcv1 (Or.inl ⟨h0, by omega⟩)
      · exact (Finset.notMem_empty _ huv).elim
      · rw [Finset.mem_singleton.mp huv]
        exact hgate_adj_symm rv (cv + 1) hr (by omega) (Or.inl ⟨rfl, rfl⟩)
      · have hrpos : 1 ≤ rv := Nat.pos_of_ne_zero h0
        rcases Finset.mem_insert.mp huv with rfl | h'
        · exact hgate_adj (rv - 1) (cv - 1) hr1 hcv1 (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · rw [Finset.mem_singleton.mp h']
          exact hgate_adj (rv - 1) cv hr1 hc (Or.inr (Or.inl ⟨by omega, rfl⟩))
      · have hrpos : 1 ≤ rv := Nat.pos_of_ne_zero h0
        rcases Finset.mem_insert.mp huv with rfl | h'
        · exact hgate_adj (rv - 1) (cv - 1) hr1 hcv1 (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · rw [Finset.mem_singleton.mp h']
          exact hgate_adj (rv - 1) cv hr1 hc (Or.inr (Or.inl ⟨by omega, rfl⟩))
      · have hrpos : 1 ≤ rv := Nat.pos_of_ne_zero h0
        rw [Finset.mem_singleton.mp huv]
        exact hgate_adj (rv - 1) cv hr1 hc (Or.inr (Or.inl ⟨by omega, rfl⟩))
      · exact (Finset.notMem_empty _ huv).elim
      · have hrvL : rv = spL n + 1 := by have := Nat.lt_of_not_le hL; omega
        rw [Finset.mem_singleton.mp huv]
        exact hgate_adj (spL n) 2 (by omega) (by omega) (Or.inr (Or.inl ⟨hrvL, hc2eq⟩))
      · have hrvL : rv = spL n + 1 := by have := Nat.lt_of_not_le hL; omega
        rcases Finset.mem_insert.mp huv with rfl | h'
        · exact hgate_adj rv (cv - 1) hr hcv1 (Or.inl ⟨rfl, by omega⟩)
        · rw [Finset.mem_singleton.mp h']
          exact hgate_adj (spL n) cv (by omega) hc (Or.inr (Or.inl ⟨hrvL, rfl⟩))
      · rw [Finset.mem_singleton.mp huv]
        exact hgate_adj rv (cv - 1) hr hcv1 (Or.inl ⟨rfl, by omega⟩)
    rw [(spCircuit F n hn).underlyingGraph_adj_iff] at hab
    rcases hab with h | h
    · exact hdir a b h
    · exact (hdir b a h).symm
  · rw [(spCircuit F n hn).isReadOnce_iff]
    intro x u v hu hv
    have hparse : ∀ w : Fin (spSz n), (spCircuit F n hn).gate w = .var x →
        w.val / spC n = 0 ∧ w.val % spC n = 3 * x.val := fun w hw => by
      dsimp only [spCircuit] at hw
      split_ifs at hw with h0 hm0 hm1 hL hm0' hm1' hbit
      · have hpc : spPerm n (w.val / spC n) (w.val % spC n) = w.val % spC n := by
          dsimp only [spPerm]; exact ite_eq_right (by rw [h0]; omega)
        have hxi : spPerm n (w.val / spC n) (w.val % spC n) / 3 = x.val :=
          congrArg Fin.val (GateLabel.var.inj hw)
        rw [hpc] at hm0 hxi
        exact ⟨h0, by omega⟩
    obtain ⟨hu1, hu2⟩ := hparse u hu
    obtain ⟨hv1, hv2⟩ := hparse v hv
    exact Fin.ext (by
      have ha := Nat.div_add_mod u.val (spC n)
      have hb := Nat.div_add_mod v.val (spC n)
      rw [hu1, hu2] at ha; rw [hv1, hv2] at hb; linarith)

private lemma sum_singleton_sp {n : ℕ} (hn : 0 < n) (a : Fin (spSz n))
    (f : Fin (spCircuit F n hn).size → MvPolynomial (Fin n) F) :
    (∑ u ∈ ({a} : Finset (Fin (spCircuit F n hn).size)), f u) = f a :=
  Finset.sum_singleton f a

private lemma prod_pair_sp {n : ℕ} (hn : 0 < n) {a b : Fin (spSz n)} (h : a ≠ b)
    (f : Fin (spCircuit F n hn).size → MvPolynomial (Fin n) F) :
    (∏ u ∈ ({a, b} : Finset (Fin (spCircuit F n hn).size)), f u) = f a * f b :=
  Finset.prod_pair h

private lemma sum_pair_sp {n : ℕ} (hn : 0 < n) {a b : Fin (spSz n)} (h : a ≠ b)
    (f : Fin (spCircuit F n hn).size → MvPolynomial (Fin n) F) :
    (∑ u ∈ ({a, b} : Finset (Fin (spCircuit F n hn).size)), f u) = f a + f b :=
  Finset.sum_pair h

private lemma spCircuit_eval_strip (n : ℕ) (hn : 0 < n) (i : Fin n) (t : ℕ) (ht : t ≤ spL n) :
    (spCircuit F n hn).gatePoly (spGateOf t (3 * i.val) (by omega) (by dsimp [spC]; omega)) =
      X i ^ (2 ^ t) ∧
    (spCircuit F n hn).gatePoly (spGateOf t (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) =
      X i ^ (2 ^ t) ∧
    (spCircuit F n hn).gatePoly (spGateOf t (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) =
      X i ^ (n % 2 ^ t) := by
  classical
  induction t with
  | zero =>
    have h00 : (spCircuit F n hn).gatePoly
        (spGateOf 0 (3 * i.val) (by omega) (by dsimp [spC]; omega)) = X i := by
      apply (spCircuit F n hn).gatePoly_var
      obtain ⟨hd, hc⟩ := spGateOf_rc hn 0 (3 * i.val) (by omega) (by dsimp [spC]; omega)
      dsimp only [spCircuit]
      rw [ite_eq_left hd, ite_eq_left (by rw [hc]; omega)]
      congr 1; exact Fin.ext (by dsimp; rw [hc]; omega)
    have h01 : (spCircuit F n hn).gatePoly
        (spGateOf 0 (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) = X i := by
      obtain ⟨hd, hc⟩ := spGateOf_rc hn 0 (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)
      have hg : (spCircuit F n hn).gate
          (spGateOf 0 (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) = .add := by
        dsimp only [spCircuit]
        rw [ite_eq_left hd, ite_eq_right (by rw [hc]; omega), ite_eq_left (by rw [hc]; omega)]
      have hin : (spCircuit F n hn).inEdges
          (spGateOf 0 (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) =
          {spGateOf 0 (3 * i.val) (by omega) (by dsimp [spC]; omega)} := by
        dsimp only [spCircuit]
        rw [dite_eq_left hd, ite_eq_right (by rw [hc]; omega), ite_eq_left (by rw [hc]; omega)]
        refine congrArg (fun x => ({x} : Finset (Fin (spSz n)))) (spGridPt_injective hn ?_)
        rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
        exact Fin.ext (by dsimp only; rw [hc]; omega)
      rw [(spCircuit F n hn).gatePoly_add hg, hin, sum_singleton_sp]
      change C (1 : F) * _ = _; rw [map_one, one_mul, h00]
    have h02 : (spCircuit F n hn).gatePoly
        (spGateOf 0 (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) = 1 := by
      obtain ⟨hd, hc⟩ := spGateOf_rc hn 0 (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)
      have hg : (spCircuit F n hn).gate
          (spGateOf 0 (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) = .const 1 := by
        dsimp only [spCircuit]
        rw [ite_eq_left hd, ite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega)]
      rw [(spCircuit F n hn).gatePoly_const hg, map_one]
    simpa [Nat.mod_one] using ⟨h00, h01, h02⟩
  | succ t ih =>
    obtain ⟨hp0, hp1, hacc⟩ := ih (by omega)
    have h1 : (spCircuit F n hn).gatePoly
        (spGateOf (t + 1) (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) =
        X i ^ (2 ^ (t + 1)) := by
      obtain ⟨hd, hc⟩ := spGateOf_rc hn (t + 1) (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)
      have hg : (spCircuit F n hn).gate
          (spGateOf (t + 1) (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) = .mul := by
        dsimp only [spCircuit]
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by rw [hc]; omega), ite_eq_left (by rw [hc]; omega)]
      have hin : (spCircuit F n hn).inEdges
          (spGateOf (t + 1) (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)) =
          {spGateOf t (3 * i.val) (by omega) (by dsimp [spC]; omega),
           spGateOf t (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)} := by
        dsimp only [spCircuit]
        rw [dite_eq_right (by omega), dite_eq_left (by omega),
          dite_eq_right (by rw [hc]; omega), ite_eq_left (by rw [hc]; omega)]
        refine congrArg₂ (fun x y => ({x, y} : Finset (Fin (spSz n))))
          (spGridPt_injective hn ?_) (spGridPt_injective hn ?_)
        · rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
          exact Fin.ext (by dsimp only; rw [hc, hd]; simp)
        · rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
          exact Fin.ext (by dsimp only; rw [hc, hd]; simp)
      have hne := spGateOf_ne_of_col_ne hn t (3 * i.val) (3 * i.val + 1) (by omega)
        (by dsimp [spC]; omega) (by dsimp [spC]; omega) (by omega)
      rw [(spCircuit F n hn).gatePoly_mul hg, hin, prod_pair_sp hn hne]
      change (C 1 * _) * (C 1 * _) = _
      rw [map_one, one_mul, one_mul, hp0, hp1, ← pow_add, pow_succ, mul_two]
    have h0 : (spCircuit F n hn).gatePoly
        (spGateOf (t + 1) (3 * i.val) (by omega) (by dsimp [spC]; omega)) =
        X i ^ (2 ^ (t + 1)) := by
      obtain ⟨hd, hc⟩ := spGateOf_rc hn (t + 1) (3 * i.val) (by omega) (by dsimp [spC]; omega)
      have hg : (spCircuit F n hn).gate
          (spGateOf (t + 1) (3 * i.val) (by omega) (by dsimp [spC]; omega)) = .add := by
        dsimp only [spCircuit]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by rw [hc]; omega)]
      have hin : (spCircuit F n hn).inEdges
          (spGateOf (t + 1) (3 * i.val) (by omega) (by dsimp [spC]; omega)) =
          {spGateOf (t + 1) (3 * i.val + 1) (by omega) (by dsimp [spC]; omega)} := by
        dsimp only [spCircuit]
        rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by rw [hc]; omega)]
        refine congrArg (fun x => ({x} : Finset (Fin (spSz n)))) (spGridPt_injective hn ?_)
        rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
        exact Fin.ext (by dsimp only; rw [hc, hd])
      rw [(spCircuit F n hn).gatePoly_add hg, hin, sum_singleton_sp]
      change C (1 : F) * _ = _; rw [map_one, one_mul, h1]
    have h2 : (spCircuit F n hn).gatePoly
        (spGateOf (t + 1) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) =
        X i ^ (n % 2 ^ (t + 1)) := by
      obtain ⟨hd, hc⟩ := spGateOf_rc hn (t + 1) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)
      have hmod_step : n % 2 ^ (t + 1) = n % 2 ^ t + if n.testBit t then 2 ^ t else 0 := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        have h2m : (n / 2 ^ t) % 2 = 0 ∨ (n / 2 ^ t) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases h2m with hm | hm <;> simp [hm, mul_comm]
      by_cases hbit : n.testBit t = true
      · have hg : (spCircuit F n hn).gate
            (spGateOf (t + 1) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) = .mul := by
          dsimp only [spCircuit]
          rw [ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega),
            ite_eq_left (by rw [hd]; simpa using hbit)]
        have hin : (spCircuit F n hn).inEdges
            (spGateOf (t + 1) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) =
            {spGateOf t (3 * i.val + 1) (by omega) (by dsimp [spC]; omega),
             spGateOf t (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)} := by
          dsimp only [spCircuit]
          rw [dite_eq_right (by omega), dite_eq_left (by omega),
            dite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega),
            ite_eq_left (by rw [hd]; simpa using hbit)]
          refine congrArg₂ (fun x y => ({x, y} : Finset (Fin (spSz n))))
            (spGridPt_injective hn ?_) (spGridPt_injective hn ?_)
          · rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
            exact Fin.ext (by dsimp only; rw [hc, hd]; simp)
          · rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
            exact Fin.ext (by dsimp only; rw [hc, hd]; simp)
        have hne := spGateOf_ne_of_col_ne hn t (3 * i.val + 1) (3 * i.val + 2) (by omega)
          (by dsimp [spC]; omega) (by dsimp [spC]; omega) (by omega)
        rw [(spCircuit F n hn).gatePoly_mul hg, hin, prod_pair_sp hn hne]
        change (C 1 * _) * (C 1 * _) = _
        rw [map_one, one_mul, one_mul, hp1, hacc, ← pow_add, hmod_step, ite_eq_left hbit,
          add_comm]
      · have hbf : n.testBit t = false := Bool.eq_false_iff.mpr hbit
        have hg : (spCircuit F n hn).gate
            (spGateOf (t + 1) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) = .add := by
          dsimp only [spCircuit]
          rw [ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega),
            ite_eq_right (by rw [hd]; simpa using hbit)]
        have hin : (spCircuit F n hn).inEdges
            (spGateOf (t + 1) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) =
            {spGateOf t (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)} := by
          dsimp only [spCircuit]
          rw [dite_eq_right (by omega), dite_eq_left (by omega),
            dite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega),
            ite_eq_right (by rw [hd]; simpa using hbit)]
          refine congrArg (fun x => ({x} : Finset (Fin (spSz n)))) (spGridPt_injective hn ?_)
          rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
          exact Fin.ext (by dsimp only; rw [hc, hd]; simp)
        rw [(spCircuit F n hn).gatePoly_add hg, hin, sum_singleton_sp]
        change C (1 : F) * _ = _
        rw [map_one, one_mul, hacc, hmod_step, hbf]; simp
    exact ⟨h0, h1, h2⟩

private lemma spCircuit_eval_bot (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (spCircuit F n hn).gatePoly
        (spGateOf (spL n + 1) (3 * k + 2) (by omega) (by dsimp [spC]; omega)) =
      ∑ i : Fin (k + 1), (X ⟨i.val, by omega⟩ : MvPolynomial (Fin n) F) ^ n := by
  classical
  have hn_lt_2L : n < 2 ^ spL n := Nat.lt_pow_succ_log_self (by omega) n
  have hstrip_L : ∀ i : Fin n,
      (spCircuit F n hn).gatePoly
        (spGateOf (spL n) (3 * i.val + 2) (by omega) (by dsimp [spC]; omega)) = X i ^ n :=
    fun i => by
      have h := (spCircuit_eval_strip (F := F) n hn i (spL n) le_rfl).2.2
      rwa [Nat.mod_eq_of_lt hn_lt_2L] at h
  induction k with
  | zero =>
    obtain ⟨hd, hc⟩ := spGateOf_rc hn (spL n + 1) 2 (by omega) (by dsimp [spC]; omega)
    have hg : (spCircuit F n hn).gate
        (spGateOf (spL n + 1) 2 (by omega) (by dsimp [spC]; omega)) = .add := by
      dsimp only [spCircuit]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hin : (spCircuit F n hn).inEdges
        (spGateOf (spL n + 1) 2 (by omega) (by dsimp [spC]; omega)) =
        {spGateOf (spL n) 2 (by omega) (by dsimp [spC]; omega)} := by
      dsimp only [spCircuit]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by rw [hc]; omega), ite_eq_left hc]
      rfl
    rw [(spCircuit F n hn).gatePoly_add hg, hin, sum_singleton_sp]
    change C (1 : F) * _ = _; rw [map_one, one_mul]
    simpa using hstrip_L ⟨0, hk⟩
  | succ k ih =>
    have hcopy : ∀ c (hc1 : 2 < c) (hc2 : c < spC n) (hm : c % 3 ≠ 2),
        (spCircuit F n hn).gatePoly (spGateOf (spL n + 1) c (by omega) hc2) =
          (spCircuit F n hn).gatePoly (spGateOf (spL n + 1) (c - 1) (by omega) (by omega)) :=
      fun c hc1 hc2 hm => by
        obtain ⟨hd, hc⟩ := spGateOf_rc hn (spL n + 1) c (by omega) hc2
        have hg : (spCircuit F n hn).gate (spGateOf (spL n + 1) c (by omega) hc2) = .add := by
          dsimp only [spCircuit]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hin : (spCircuit F n hn).inEdges (spGateOf (spL n + 1) c (by omega) hc2) =
            {spGateOf (spL n + 1) (c - 1) (by omega) (by omega)} := by
          dsimp only [spCircuit]
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            ite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega),
            ite_eq_right (by rw [hc]; exact hm)]
          refine congrArg (fun x => ({x} : Finset (Fin (spSz n)))) (spGridPt_injective hn ?_)
          rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
          exact Fin.ext (by dsimp only; rw [hc, hd])
        rw [(spCircuit F n hn).gatePoly_add hg, hin, sum_singleton_sp]
        change C (1 : F) * _ = _; rw [map_one, one_mul]
    have hc3 : (spCircuit F n hn).gatePoly
        (spGateOf (spL n + 1) (3 * k + 3) (by omega) (by dsimp [spC]; omega)) =
        (spCircuit F n hn).gatePoly
          (spGateOf (spL n + 1) (3 * k + 2) (by omega) (by dsimp [spC]; omega)) :=
      hcopy (3 * k + 3) (by omega) (by dsimp [spC]; omega) (by omega)
    have hc4 : (spCircuit F n hn).gatePoly
        (spGateOf (spL n + 1) (3 * k + 4) (by omega) (by dsimp [spC]; omega)) =
        (spCircuit F n hn).gatePoly
          (spGateOf (spL n + 1) (3 * k + 3) (by omega) (by dsimp [spC]; omega)) :=
      hcopy (3 * k + 4) (by omega) (by dsimp [spC]; omega) (by omega)
    obtain ⟨hd, hc⟩ := spGateOf_rc hn (spL n + 1) (3 * (k + 1) + 2) (by omega)
      (by dsimp [spC]; omega)
    have hg : (spCircuit F n hn).gate
        (spGateOf (spL n + 1) (3 * (k + 1) + 2) (by omega) (by dsimp [spC]; omega)) = .add := by
      dsimp only [spCircuit]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    let a : Fin (spSz n) := spGateOf (spL n + 1) (3 * k + 4) (by omega) (by dsimp [spC]; omega)
    let b : Fin (spSz n) := spGateOf (spL n) (3 * (k + 1) + 2) (by omega) (by dsimp [spC]; omega)
    have hne : a ≠ b := fun h => by
      have := congrArg (spGridPt hn) h
      rw [spGridPt_gateOf hn, spGridPt_gateOf hn] at this
      have hv := congrArg Fin.val this; dsimp at hv
      have : spL n * spC n + (3 * (k + 1) + 2) < (spL n + 1) * spC n := by
        dsimp [spC]; nlinarith
      omega
    have hin : (spCircuit F n hn).inEdges
        (spGateOf (spL n + 1) (3 * (k + 1) + 2) (by omega) (by dsimp [spC]; omega)) = {a, b} := by
      dsimp only [spCircuit]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by rw [hc]; omega), ite_eq_right (by rw [hc]; omega),
        ite_eq_left (by rw [hc]; omega)]
      refine congrArg₂ (fun x y => ({x, y} : Finset (Fin (spSz n))))
        (spGridPt_injective hn ?_) (spGridPt_injective hn ?_)
      · dsimp only [a]; rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
        exact Fin.ext (by dsimp only; rw [hc, hd]; omega)
      · dsimp only [b]; rw [spGridPt_gateOf hn, spGridPt_gateOf hn]
        exact Fin.ext (by dsimp only; rw [hc])
    rw [(spCircuit F n hn).gatePoly_add hg, hin, sum_pair_sp hn hne]
    change C (1 : F) * _ + C (1 : F) * _ = _
    rw [map_one, one_mul, one_mul]
    dsimp only [a, b]
    rw [hc4, hc3, ih (by omega) hstrip_L, hstrip_L ⟨k + 1, hk⟩]
    symm; exact Fin.sum_univ_castSucc (fun i : Fin (k + 2) =>
      (X ⟨i.val, by omega⟩ : MvPolynomial (Fin n) F) ^ n)

/-- Upper bound `C_p^r(∑ x_i^n) ≤ 3 * n * (Nat.log 2 n + 3) + 1`: repeated squaring on `3`-column
strips of `triGrid (L + 2) (3 * n)` with a bottom collector row. -/
theorem sum_powers_ro_planar_upper (n : ℕ) :
    readOncePlanarCircuitSize (∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ n) ≤
      3 * n * (Nat.log 2 n + 3) + 1 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    let Φ : ArithCircuit F (Fin 0) :=
      { size := 1
        gate := fun _ => .const 0
        inEdges := fun _ => ∅
        wireWeight := fun _ _ => 1
        acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
        input_inEdges_empty := fun _ _ => rfl }
    have hP : Φ.IsPlanar := Φ.isPlanar_iff.mpr (isPlanarGraph_of_isAcyclic _
      (fun v p hp => by
        have hlen := hp.three_le_length
        cases hq : p with
        | nil => simp [hq] at hlen
        | cons hadj _ => exact (Φ.underlyingGraph.ne_of_adj hadj (Subsingleton.elim _ _)).elim))
    have hro : Φ.IsReadOnce := Φ.isReadOnce_iff.mpr fun x => x.elim0
    have hcomp : Φ.Computes (∑ i : Fin 0, (X i : MvPolynomial (Fin 0) F) ^ 0) :=
      (Φ.computes_iff _).mpr ⟨⟨0, Nat.zero_lt_one⟩, by
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        rw [Φ.gatePoly_const (c := (0 : F)) rfl, map_zero]⟩
    have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin 0),
        Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsReadOncePlanar ∧
          Ψ.Computes (∑ i : Fin 0, (X i : MvPolynomial (Fin 0) F) ^ 0)} :=
      ⟨Φ, rfl, (Φ.isFanInTwo_iff).mpr fun _ => by simp [Φ],
        (Φ.isReadOncePlanar_iff).mpr ⟨hP, hro⟩, hcomp⟩
    exact Nat.sInf_le hmem
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨hfi, hP, hro⟩ := spCircuit_isFanInTwo_planar_readOnce (F := F) n hn
    have hcomp : (spCircuit F n hn).Computes (∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ n) := by
      rw [(spCircuit F n hn).computes_iff]
      refine ⟨spGateOf (spL n + 1) (3 * (n - 1) + 2) (by omega) (by dsimp [spC]; omega), ?_⟩
      rw [spCircuit_eval_bot (F := F) n hn (n - 1) (by omega)]
      refine Fintype.sum_equiv (finCongr (by omega : n - 1 + 1 = n)) _ _ fun i => rfl
    have hsz : (spCircuit F n hn).size ≤ 3 * n * (Nat.log 2 n + 3) + 1 := by
      dsimp only [spCircuit, spSz, spR, spC, spL]; nlinarith
    have hmem : (spCircuit F n hn).size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin n),
        Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsReadOncePlanar ∧
        Ψ.Computes (∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ n)} :=
      ⟨spCircuit F n hn, rfl, hfi, ((spCircuit F n hn).isReadOncePlanar_iff).mpr ⟨hP, hro⟩, hcomp⟩
    exact (Nat.sInf_le hmem).trans hsz

/-- Reachable ancestor vertices of `v` in an arithmetic circuit `Φ` (including `v` itself). -/
private def ancestorSet {F ι : Type*} (Φ : ArithCircuit F ι) (v : Fin Φ.size) : Finset (Fin Φ.size)
    :=
  insert v ((Φ.inEdges v).attach.biUnion fun u => ancestorSet Φ u.1)
termination_by v.val
decreasing_by exact Fin.lt_def.mp (Φ.acyclic v u.1 u.2)

private lemma ancestorSet_le {F ι : Type*} (Φ : ArithCircuit F ι) (v : Fin Φ.size) :
    ∀ w ∈ ancestorSet Φ v, w ≤ v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro w hw
    rw [ancestorSet] at hw
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact le_rfl
    · obtain ⟨u, _, hwu⟩ := Finset.mem_biUnion.mp h'
      have hlt : u.1 < v := Φ.acyclic v u.1 u.2
      exact (ih u.1.val (hv ▸ Fin.lt_def.mp hlt) u.1 rfl w hwu).trans hlt.le

private lemma exists_walk_of_mem_ancestorSet {F ι : Type*} (Φ : ArithCircuit F ι)
    (v : Fin Φ.size) :
    ∀ w ∈ ancestorSet Φ v,
      ∃ p : Φ.underlyingGraph.Walk w v, p.IsPath ∧ ∀ z ∈ p.support, z ≤ v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro w hw
    rw [ancestorSet] at hw
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun z hz => by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz.le⟩
    · obtain ⟨u, _, hwu⟩ := Finset.mem_biUnion.mp h'
      have hlt : u.1 < v := Φ.acyclic v u.1 u.2
      obtain ⟨p, hp, hle⟩ := ih u.1.val (hv ▸ Fin.lt_def.mp hlt) u.1 rfl w hwu
      have hadj : Φ.underlyingGraph.Adj u.1 v := Φ.underlyingGraph_adj_iff.mpr (Or.inl u.2)
      have hv_not : v ∉ p.support := fun hmem => not_lt_of_ge (hle v hmem) hlt
      let q : Φ.underlyingGraph.Walk w v := p.concat hadj
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
        exact ⟨hp.support_nodup, List.nodup_singleton v, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]; rintro rfl; exact hv_not hx⟩
      refine ⟨q, hq_path, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append] at hz
      rcases hz with hz | hz
      · exact (hle z hz).trans hlt.le
      · exact (List.mem_singleton.mp hz).le

/-- In any formula (`IsFormula`), the ancestor subtrees of distinct children of `v` are disjoint. -/
private lemma disjoint_ancestorSet_of_isFormula {F ι : Type*} (Φ : ArithCircuit F ι)
    (hF : Φ.IsFormula) (v : Fin Φ.size) {u₁ u₂ : Fin Φ.size}
    (h1 : u₁ ∈ Φ.inEdges v) (h2 : u₂ ∈ Φ.inEdges v) (hne : u₁ ≠ u₂) :
    Disjoint (ancestorSet Φ u₁) (ancestorSet Φ u₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨p1, hp1, hle1⟩ := exists_walk_of_mem_ancestorSet Φ u₁ w hw1
  obtain ⟨p2, hp2, hle2⟩ := exists_walk_of_mem_ancestorSet Φ u₂ w hw2
  have hadj1 : Φ.underlyingGraph.Adj u₁ v := Φ.underlyingGraph_adj_iff.mpr (Or.inl h1)
  have hadj2 : Φ.underlyingGraph.Adj u₂ v := Φ.underlyingGraph_adj_iff.mpr (Or.inl h2)
  have hv1 : v ∉ p1.support := fun hm => not_lt_of_ge (hle1 v hm) (Φ.acyclic v u₁ h1)
  have hv2 : v ∉ p2.support := fun hm => not_lt_of_ge (hle2 v hm) (Φ.acyclic v u₂ h2)
  let q1 : Φ.underlyingGraph.Path w v := ⟨p1.concat hadj1, by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    exact ⟨hp1.support_nodup, List.nodup_singleton v, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; rintro rfl; exact hv1 hx⟩⟩
  let q2 : Φ.underlyingGraph.Path w v := ⟨p2.concat hadj2, by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    exact ⟨hp2.support_nodup, List.nodup_singleton v, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; rintro rfl; exact hv2 hx⟩⟩
  have : Subsingleton (Φ.underlyingGraph.Path w v) :=
    SimpleGraph.IsAcyclic.subsingleton_path (Φ.isFormula_iff.mp hF) w v
  have huniq : q1 = q2 := Subsingleton.elim q1 q2
  have hrev := congrArg (fun q : Φ.underlyingGraph.Path w v => q.1.reverse) huniq
  have h1r : q1.1.reverse = SimpleGraph.Walk.cons hadj1.symm p1.reverse :=
    SimpleGraph.Walk.reverse_concat p1 hadj1
  have h2r : q2.1.reverse = SimpleGraph.Walk.cons hadj2.symm p2.reverse :=
    SimpleGraph.Walk.reverse_concat p2 hadj2
  rw [h1r, h2r] at hrev
  have hsupp := congrArg SimpleGraph.Walk.support hrev
  simp only [SimpleGraph.Walk.support_cons] at hsupp
  have hps : p1.reverse.support = p2.reverse.support := (List.cons.inj hsupp).2
  have hhead : ∀ {a b : Fin Φ.size} (q : Φ.underlyingGraph.Walk a b),
      q.support.head? = some a := fun q => by cases q <;> rfl
  have hu : some u₁ = some u₂ :=
    (hhead p1.reverse).symm.trans (by rw [hps]; exact hhead p2.reverse)
  exact hne (Option.some.inj hu)

/-- In any formula `Φ`, the degree of `x_i` in `Φ.gatePoly v` is at most the number of `x_i`-leaves
in `ancestorSet Φ v`. -/
private lemma degreeOf_le_card_var_ancestors [DecidableEq F] {n : ℕ} (Φ : ArithCircuit F (Fin n))
    (hF : Φ.IsFormula) (i : Fin n) (v : Fin Φ.size) :
    (Φ.gatePoly v).degreeOf i ≤
      ((ancestorSet Φ v).filter fun w => Φ.gate w = GateLabel.var i).card := by
  classical
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    cases hgv : Φ.gate v with
    | const c => rw [Φ.gatePoly_const hgv, degreeOf_C]; exact Nat.zero_le _
    | var j =>
      rw [Φ.gatePoly_var hgv]
      by_cases hji : j = i
      · subst hji
        have hmem : v ∈ (ancestorSet Φ v).filter fun w => Φ.gate w = GateLabel.var j :=
          Finset.mem_filter.mpr ⟨by rw [ancestorSet]; exact Finset.mem_insert_self _ _, hgv⟩
        have hpos : 1 ≤ ((ancestorSet Φ v).filter fun w => Φ.gate w = GateLabel.var j).card :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        rw [MvPolynomial.degreeOf_X_self]
        exact hpos
      · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hji)]
        exact Nat.zero_le _
    | add =>
      rw [Φ.gatePoly_add hgv]
      have hdeg_sum : ∀ (S : Finset (Fin Φ.size)),
          (∑ u ∈ S, C (Φ.wireWeight u v) * Φ.gatePoly u).degreeOf i ≤
            S.sup fun u => (Φ.gatePoly u).degreeOf i := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sup_insert]
          refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le_max ?_ ihs)
          exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [degreeOf_C, zero_add])
      refine (hdeg_sum (Φ.inEdges v)).trans (Finset.sup_le fun u hu => ?_)
      have hlt : u.val < k := hv ▸ Fin.lt_def.mp (Φ.acyclic v u hu)
      refine (ih u.val hlt u rfl).trans (Finset.card_le_card fun w hw => ?_)
      obtain ⟨hwa, hwg⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨?_, hwg⟩
      rw [ancestorSet]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, hwa⟩)
    | mul =>
      rw [Φ.gatePoly_mul hgv]
      have hdeg_prod : ∀ (S : Finset (Fin Φ.size)),
          (∏ u ∈ S, C (Φ.wireWeight u v) * Φ.gatePoly u).degreeOf i ≤
            ∑ u ∈ S, (Φ.gatePoly u).degreeOf i := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          refine (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add ?_ ihs)
          exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [degreeOf_C, zero_add])
      have hdisj : Set.PairwiseDisjoint (Φ.inEdges v : Set (Fin Φ.size))
          (fun u => (ancestorSet Φ u).filter fun w => Φ.gate w = GateLabel.var i) := by
        intro u₁ hu₁ u₂ hu₂ hne
        exact (disjoint_ancestorSet_of_isFormula Φ hF v hu₁ hu₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub : (Φ.inEdges v).biUnion (fun u =>
          (ancestorSet Φ u).filter fun w => Φ.gate w = GateLabel.var i) ⊆
          (ancestorSet Φ v).filter fun w => Φ.gate w = GateLabel.var i := by
        intro w hw
        obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨hwa, hwg⟩ := Finset.mem_filter.mp hwu
        refine Finset.mem_filter.mpr ⟨?_, hwg⟩
        rw [ancestorSet]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _,
          hwa⟩)
      calc (∏ u ∈ Φ.inEdges v, C (Φ.wireWeight u v) * Φ.gatePoly u).degreeOf i
          ≤ ∑ u ∈ Φ.inEdges v, (Φ.gatePoly u).degreeOf i := hdeg_prod (Φ.inEdges v)
        _ ≤ ∑ u ∈ Φ.inEdges v, ((ancestorSet Φ u).filter fun w => Φ.gate w = .var i).card :=
            Finset.sum_le_sum fun u hu => ih u.val (hv ▸ Fin.lt_def.mp (Φ.acyclic v u hu)) u rfl
        _ = ((Φ.inEdges v).biUnion fun u => (ancestorSet Φ u).filter fun w => Φ.gate w =
          .var i).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ ((ancestorSet Φ v).filter fun w => Φ.gate w = .var i).card := Finset.card_le_card hsub

private def powExpr {n : ℕ} (i : Fin n) : ℕ → ArithExpr F (Fin n)
  | 0 => .const 1
  | k + 1 => .mul 1 1 (.var i) (powExpr i k)

private lemma eval_powExpr {n : ℕ} (i : Fin n) (k : ℕ) :
    (powExpr (F := F) i k).eval = X i ^ k := by
  induction k with
  | zero => simp [powExpr]
  | succ k ih => simp [powExpr, ih, pow_succ']

/-- Lower bound `n² ≤ L(∑ x_i^n)` for every `n : ℕ` and field `F`. -/
theorem sum_powers_formula_lower (n : ℕ) :
    n ^ 2 ≤ formulaSize (∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ n) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    let f : MvPolynomial (Fin n) F := ∑ i : Fin n, X i ^ n
    -- Witness that `f` is computable by a fan-in-2 formula (`ArithExpr`).
    let fExpr : ArithExpr F (Fin n) :=
      ArithExpr.sumList ((Finset.univ : Finset (Fin n)).toList.map fun i => (1, powExpr i n))
    have hfExpr_eval : fExpr.eval = f := by
      dsimp only [fExpr, f]; rw [ArithExpr.eval_sumList, List.map_map]
      have h1 : ((Finset.univ : Finset (Fin n)).toList.map
          ((fun p : F × ArithExpr F (Fin n) => C p.1 * p.2.eval) ∘
            fun i : Fin n => (1, powExpr (F := F) i n))).sum =
          ∑ i : Fin n, C (1 : F) * (powExpr (F := F) i n).eval := by
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => by rw [eval_powExpr, map_one, one_mul]
    let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
      Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes f}
    have hne : S.Nonempty := by
      obtain ⟨Φ, hsz, hfi, hout, _, hev, _⟩ := fExpr.exists_formula
      exact ⟨Φ.size, Φ, rfl, hfi, isFormula_of_outdeg_le_one Φ hout,
        (Φ.computes_iff f).mpr
          ⟨⟨Φ.size - 1, by have := fExpr.size_pos; omega⟩, hev.trans hfExpr_eval⟩⟩
    obtain ⟨Φ, hsz, _, hF, hcomp⟩ := Nat.sInf_mem hne
    obtain ⟨o, ho⟩ := (Φ.computes_iff f).mp hcomp
    have hdeg_i : ∀ i : Fin n, n ≤ f.degreeOf i := fun i => by
      have hcoeff : f.coeff (Finsupp.single i n) = 1 := by
        dsimp only [f]; rw [coeff_sum]
        rw [Finset.sum_eq_single i]
        · rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
        · intro j _ hji
          rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right]
          intro h
          have := congrArg (fun d : Fin n →₀ ℕ => d j) h
          simp [hji, hn0] at this
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmem : Finsupp.single i n ∈ f.support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      rw [degreeOf_eq_sup]
      calc n = (Finsupp.single i n) i := by simp
        _ ≤ f.support.sup fun m => m i := Finset.le_sup (f := fun m : Fin n →₀ ℕ => m i) hmem
    have hcard_i : ∀ i : Fin n, n ≤ (Finset.univ.filter fun w : Fin Φ.size => Φ.gate w =
        GateLabel.var i).card :=
      fun i => by
        calc n ≤ f.degreeOf i := hdeg_i i
          _ = (Φ.gatePoly o).degreeOf i := by rw [ho]
          _ ≤ ((ancestorSet Φ o).filter fun w => Φ.gate w = GateLabel.var i).card :=
              degreeOf_le_card_var_ancestors Φ hF i o
          _ ≤ (Finset.univ.filter fun w : Fin Φ.size => Φ.gate w = GateLabel.var i).card :=
              Finset.card_le_card fun w hw =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
        (fun i => Finset.univ.filter fun w : Fin Φ.size => Φ.gate w = GateLabel.var i) := by
      intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
      intro w hwi hwj
      have h1 := (Finset.mem_filter.mp hwi).2
      have h2 := (Finset.mem_filter.mp hwj).2
      exact hij (GateLabel.var.inj (h1.symm.trans h2))
    have hle_sz : n ^ 2 ≤ Φ.size := by
      calc n ^ 2 = ∑ _i : Fin n, n := by simp [sq]
        _ ≤ ∑ i : Fin n,
              (Finset.univ.filter fun w : Fin Φ.size => Φ.gate w = GateLabel.var i).card :=
            Finset.sum_le_sum fun i _ => hcard_i i
        _ = (Finset.univ.biUnion fun i : Fin n =>
              Finset.univ.filter fun w : Fin Φ.size => Φ.gate w = GateLabel.var i).card :=
            (Finset.card_biUnion (fun i hi j hj hij => hdisj hi hj hij)).symm
        _ ≤ (Finset.univ : Finset (Fin Φ.size)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Φ.size := by simp
    exact hle_sz.trans (le_of_eq hsz)

/-- **`Lemma lemma:easy`** (`ro-planar-circuits.tex:125-133`, `intro.tex:91`): for every field `F`
and `n : ℕ`, `f_n(x) = ∑_{i=1}^n x_i^n` has `C_p^r(f_n) = O(n log n)` and `L(f_n) ≥ n²`. -/
theorem sum_powers_ro_planar_vs_formula (n : ℕ) :
    let f : MvPolynomial (Fin n) F := ∑ i : Fin n, X i ^ n
    readOncePlanarCircuitSize f ≤ 3 * n * (Nat.log 2 n + 3) + 1 ∧ n ^ 2 ≤ formulaSize f :=
  ⟨sum_powers_ro_planar_upper n, sum_powers_formula_lower n⟩

end SumPowersEval

end SumPowersSeparation

end Papers.arxiv_2509_11322
