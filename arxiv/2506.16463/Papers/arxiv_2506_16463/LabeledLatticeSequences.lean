module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly Lynch, Michael Weselcouch,
   "Generalized Hockey Stick Theorem", arXiv:2506.16463 (v1), https://arxiv.org/abs/2506.16463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16463.TauSurgery
public import Papers.arxiv_2506_16463.FixedPointBijection

/-!
# The Sign-Reversing Involution on Labeled Lattice Sequences

This module formalizes the five-case sign-reversing involution `\tau` from Section 3
(`\label{Big Boy}`, `main.tex` lines 489–703) of Molly Lynch
and Michael Weselcouch, *Generalized Hockey Stick Theorem* (`arXiv:2506.16463`), under standard
Lean axioms.

## Main declarations

* `tau`: The five-case sign-reversing involution on `labeledLatticeSequences k n r`, with
  definitional unfolding `tau_def` and case-evaluation lemmas `tau_eq_case1` through
  `tau_eq_case5`.
* `tau_mem`, `tau_tau`, `tau_fixed_iff`, `tau_sign_neg`, `sign_eq_one_of_tau_eq_self`,
  `tau_isSignReversingInvolution`: Well-definedness, involutivity, fixed-point characterization,
  sign-reversal, fixed-point sign positivity, and `IsSignReversingInvolution` certification.
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

/-! ### Section 3: The Involution `tau` -/

/-- The five-case sign-reversing involution `\tau` on labeled lattice sequences. -/
def tau (k n r : ℕ) (x : LabeledTableau × LatticeSequence) :
    LabeledTableau × LatticeSequence :=
  let η := r * k + n + 1
  let ω := x.2.omega η
  let γ := x.2.gamma η
  let μ := x.2.mu η
  let ν := nu k n r x.1 x.2
  if μ < r * ω then
    (tableauCons x.1 (μ % r), tauSeqCase1 η γ.toNat (μ / r) x.2)
  else if x.1.shape = [] then
    x
  else if γ ≤ (ν : ℤ) then
    if x.1.rowSize 0 = 2 then
      (tableauDiagDown x.1, tauSeqCase3 η ν x.2)
    else
      (tableauDiagDown x.1, tauSeqCase4 ν x.2)
  else
    (tableauInsertFirst x.1 (μ % r), tauSeqCase5 γ.toNat x.2)

/-- Definitional unfolding of `tau`. -/
theorem tau_def (k n r : ℕ) (x : LabeledTableau × LatticeSequence) :
    tau k n r x =
      let η := r * k + n + 1
      let ω := x.2.omega η
      let γ := x.2.gamma η
      let μ := x.2.mu η
      let ν := nu k n r x.1 x.2
      if μ < r * ω then
        (tableauCons x.1 (μ % r), tauSeqCase1 η γ.toNat (μ / r) x.2)
      else if x.1.shape = [] then
        x
      else if γ ≤ (ν : ℤ) then
        if x.1.rowSize 0 = 2 then
          (tableauDiagDown x.1, tauSeqCase3 η ν x.2)
        else
          (tableauDiagDown x.1, tauSeqCase4 ν x.2)
      else
        (tableauInsertFirst x.1 (μ % r), tauSeqCase5 γ.toNat x.2) :=
  rfl

/-- Evaluation of `tau` in Case 1 (`\mu < r \cdot \omega`). -/
theorem tau_eq_case1 (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (h : x.2.mu (r * k + n + 1) < r * x.2.omega (r * k + n + 1)) :
    tau k n r x =
      (tableauCons x.1 (x.2.mu (r * k + n + 1) % r),
        tauSeqCase1 (r * k + n + 1) (x.2.gamma (r * k + n + 1)).toNat
          (x.2.mu (r * k + n + 1) / r) x.2) := by
  rw [tau_def, ite_eq_left h]

/-- Evaluation of `tau` in Case 2 (`\mu \ge r \cdot \omega` and `sh(\lambda) = ()`). -/
theorem tau_eq_case2 (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hμ : r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1))
    (hsh : x.1.shape = []) :
    tau k n r x = x := by
  rw [tau_def, ite_eq_right (by omega), ite_eq_left hsh]

/-- Evaluation of `tau` in Case 3 (`\mu \ge r \omega`, `|\lambda_1| = 2`, `\gamma \le \nu`). -/
theorem tau_eq_case3 (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hμ : r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1))
    (hsh : x.1.shape ≠ [])
    (hγ : x.2.gamma (r * k + n + 1) ≤ (nu k n r x.1 x.2 : ℤ))
    (hr : x.1.rowSize 0 = 2) :
    tau k n r x =
      (tableauDiagDown x.1, tauSeqCase3 (r * k + n + 1) (nu k n r x.1 x.2) x.2) := by
  rw [tau_def, ite_eq_right (by omega), ite_eq_right hsh, ite_eq_left hγ, ite_eq_left hr]

/-- Evaluation of `tau` in Case 4 (`\mu \ge r \omega`, `|\lambda_1| > 2`, `\gamma \le \nu`). -/
theorem tau_eq_case4 (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hμ : r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1))
    (hsh : x.1.shape ≠ [])
    (hγ : x.2.gamma (r * k + n + 1) ≤ (nu k n r x.1 x.2 : ℤ))
    (hr : 2 < x.1.rowSize 0) :
    tau k n r x = (tableauDiagDown x.1, tauSeqCase4 (nu k n r x.1 x.2) x.2) := by
  rw [tau_def, ite_eq_right (by omega), ite_eq_right hsh, ite_eq_left hγ, ite_eq_right (by omega)]

/-- Evaluation of `tau` in Case 5 (`\mu \ge r \omega`, `sh(\lambda) \ne ()`, `\gamma > \nu`). -/
theorem tau_eq_case5 (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hμ : r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1))
    (hsh : x.1.shape ≠ [])
    (hγ : (nu k n r x.1 x.2 : ℤ) < x.2.gamma (r * k + n + 1)) :
    tau k n r x =
      (tableauInsertFirst x.1 (x.2.mu (r * k + n + 1) % r),
        tauSeqCase5 (x.2.gamma (r * k + n + 1)).toNat x.2) := by
  rw [tau_def, ite_eq_right (by omega), ite_eq_right hsh, ite_eq_right (by omega)]

/-! ### Case-by-Case Proof of Well-Definedness, Involution, and Sign Reversal -/

private lemma compDiagDown_mem_boundedCompositions {k r : ℕ} {α : List ℕ}
    (hα : α ∈ boundedCompositions k r) (hne : α ≠ []) :
    compDiagDown α ∈ boundedCompositions k r := by
  rcases α with _ | ⟨a, as⟩
  · exact absurd rfl hne
  · rw [mem_boundedCompositions_iff] at hα ⊢
    have hbd := hα.2 a List.mem_cons_self
    rw [compDiagDown_cons]
    split_ifs with ha
    · refine ⟨by simp only [List.sum_cons] at hα ⊢; omega, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · exact hα.2 b (List.mem_cons_of_mem a hb)
    · exact ⟨by simp only [List.sum_cons] at hα ⊢; omega,
        fun b hb ↦ hα.2 b (List.mem_cons_of_mem a hb)⟩

private lemma case1_bounds_of_lt {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r)
    (hμ : L.mu (r * k + n + 1) < r * L.omega (r * k + n + 1)) :
    1 ≤ r ∧ 1 ≤ L.omega (r * k + n + 1) ∧ 2 ≤ L.height ∧ 0 ≤ L.gamma (r * k + n + 1) ∧
      (L.gamma (r * k + n + 1)).toNat < r * k + n + 1 ∧ r * k + n + 1 ≤ L.width ∧
      L.entry (L.gamma (r * k + n + 1)).toNat <
        L.entry ((L.gamma (r * k + n + 1)).toNat + 1) ∧
      L.mu (r * k + n + 1) / r + 1 ≤ L.omega (r * k + n + 1) := by
  have hweq := width_eq_of_mem hx
  have hheq := height_eq_of_mem hx
  let η := r * k + n + 1
  have hμ' : L.mu η < r * L.omega η := hμ
  have hr : 1 ≤ r := by
    by_contra hr0
    have hz : r = 0 := by omega
    rw [hz, zero_mul] at hμ'
    omega
  have hω : 1 ≤ L.omega η := by
    by_contra hω0
    have hz : L.omega η = 0 := by omega
    rw [hz, mul_zero] at hμ'
    omega
  have hηw : η ≤ L.width := by rw [hweq]; omega
  have hμlt : L.mu η < η := by
    have hωh : L.omega η ≤ L.height := L.omega_le_height η
    have hhk : L.height ≤ k := by rw [hheq]; omega
    have hmul : r * L.omega η ≤ r * k := Nat.mul_le_mul_left r (le_trans hωh hhk)
    omega
  have hγpos := L.gamma_nonneg_of_mu_lt (by omega : η ≤ L.width + 1) hμlt
  have hγlt : (L.gamma η).toNat < η := by
    have hlt := L.gamma_lt_eta η
    omega
  have h2h : 2 ≤ L.height := by
    have h1 := hγpos.2
    have h2 : L.entry η + L.omega η = L.entry (η + 1) := L.omega_add_entry hηw
    have h3 : L.entry (η + 1) ≤ L.height := L.entry_le_height (η + 1)
    omega
  have hdiv : L.mu η / r + 1 ≤ L.omega η := by
    have hmul := Nat.mul_div_le (L.mu η) r
    have hlt : r * (L.mu η / r) < r * L.omega η := lt_of_le_of_lt hmul hμ'
    have hlt' : L.mu η / r < L.omega η := Nat.lt_of_mul_lt_mul_left hlt
    omega
  exact ⟨hr, hω, h2h, hγpos.1, hγlt, hηw, L.entry_lt_succ_of_gamma_nonneg hγpos.1, hdiv⟩

private lemma tau_case1_props {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r)
    (hμ : L.mu (r * k + n + 1) < r * L.omega (r * k + n + 1)) :
    tau k n r (t, L) ∈ labeledLatticeSequences k n r ∧
      tau k n r (tau k n r (t, L)) = (t, L) ∧
      (tau k n r (t, L)).1.sign = -t.sign := by
  have hweq := width_eq_of_mem hx
  have hheq := height_eq_of_mem hx
  have hsb := shape_bounds_of_mem hx
  rcases case1_bounds_of_lt hx hμ with
    ⟨hr, hω1, h2h_L, hγnonneg, hγlt, hηw, hent_lt, hdiv⟩
  let η := r * k + n + 1
  let g := (L.gamma η).toNat
  let q := L.mu η / r
  let a := L.mu η % r
  let t' := tableauCons t a
  let L' := tauSeqCase1 η g q L
  have hcond : g < η ∧ η ≤ L.width ∧ L.entry g < L.entry (g + 1) ∧ q + 1 ≤ L.omega η :=
    ⟨hγlt, hηw, hent_lt, hdiv⟩
  have hτ : tau k n r (t, L) = (t', L') := tau_eq_case1 k n r hμ
  have har : a < r := Nat.mod_lt (L.mu η) hr
  have hα' : t'.shape ∈ boundedCompositions k r := by
    rw [mem_boundedCompositions_iff, tableauCons_shape, compUp_sum]
    have h2 : 2 ≤ k - t.shape.sum := by rw [← hheq]; exact h2h_L
    refine ⟨by omega, fun b hb ↦ ?_⟩
    rw [compUp_def, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨le_rfl, by omega⟩
    · exact hsb b hb
  have ht' : t' ∈ labeledTableaux t'.shape r := by
    rw [tableauCons_shape]
    exact (tableauCons_mem_labeledTableaux_iff t t.shape a r).mpr
      ⟨(mem_labeledLatticeSequences_iff.mp hx).2.1, har⟩
  have hLw' : L'.width = η + t'.shape.length := by
    rw [tauSeqCase1_width hcond, hweq, tableauCons_shape, compUp_length]
    omega
  have hLh' : L'.height = k - t'.shape.sum := by
    have h2h : 2 ≤ k - t.shape.sum := by rw [← hheq]; exact h2h_L
    have he := tauSeqCase1_entry hcond (le_refl (L.width + 2))
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at he
    change L'.entry (L.width + 2) = L.entry (L.width + 2 - 1) - 2 at he
    rw [← L'.entry_width_add_one, tauSeqCase1_width hcond, he,
      show L.width + 2 - 1 = L.width + 1 by omega, L.entry_width_add_one, hheq,
      tableauCons_shape, compUp_sum]
    omega
  have hmem' : (t', L') ∈ labeledLatticeSequences k n r :=
    mem_labeledLatticeSequences_iff.mpr ⟨hα', ht',
      (mem_latticeSequences_iff L' (η + t'.shape.length) (k - t'.shape.sum)).mpr ⟨hLw', hLh'⟩⟩
  have hω' : L'.omega η = q := by
    rw [LatticeSequence.omega_def]
    have h1 := tauSeqCase1_entry hcond (by omega : η ≤ L.width + 2)
    rw [ite_eq_right (by omega), ite_eq_left le_rfl] at h1
    have h2 := tauSeqCase1_entry hcond (by omega : η + 1 ≤ L.width + 2)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at h2
    change L'.entry η = L.entry η - 1 at h1
    change L'.entry (η + 1) = L.entry η - 1 + q at h2
    rw [h1, h2]
    exact Nat.add_sub_cancel_left (L.entry η - 1) q
  have hgm' := gamma_le_mu_ge_of_shiftSub (by omega : η ≤ L.width + 1)
    (by rw [hLw']; omega : η ≤ L'.width + 1) hγlt hent_lt
    (fun j hj ↦ by
      have he := tauSeqCase1_entry hcond (by omega : j ≤ L.width + 2)
      by_cases hjg : j ≤ g
      · rw [he, ite_eq_left hjg, ite_eq_left hjg]
      · rw [he, ite_eq_right hjg, ite_eq_left hj, ite_eq_right hjg])
  have hne' : t'.rows ≠ [] := by simp [t', tableauCons_rows]
  have hν' : nu k n r t' L' = g := by
    have hadd : nu k n r t' L' + r * L'.omega η + t'.firstLabel = r * k + n := nu_add_eq hmem' hne'
    have hfl' : t'.firstLabel = a := tableauCons_firstLabel t a
    have hdiv_eq : r * q + a = L.mu η := Nat.div_add_mod (L.mu η) r
    have hμint := L.mu_int_eq (by omega : η ≤ L.width + 1)
    have hγeq : (g : ℤ) = L.gamma η := Int.toNat_of_nonneg hγnonneg
    rw [hω', hfl'] at hadd
    omega
  have hμge' : r * L'.omega η ≤ L'.mu η := by
    have hmul : r * q ≤ L.mu η := Nat.mul_div_le (L.mu η) r
    rw [hω']; exact le_trans hmul hgm'.2
  have hγle' : L'.gamma η ≤ (nu k n r t' L' : ℤ) := by
    have hγeq : (g : ℤ) = L.gamma η := Int.toNat_of_nonneg hγnonneg
    rw [hν', hγeq]; exact hgm'.1
  have hsh' : t'.shape ≠ [] := by rw [tableauCons_shape]; exact compUp_ne_nil t.shape
  have hr2' : t'.rowSize 0 = 2 := tableauCons_rowSize_zero t a
  have hτ2 : tau k n r (t', L') = (tableauDiagDown t', tauSeqCase3 η (nu k n r t' L') L') :=
    tau_eq_case3 k n r hμge' hsh' hγle' hr2'
  have hcond3 : g < η ∧ η + 1 ≤ L'.width := by
    rw [hLw', tableauCons_shape, compUp_length]
    exact ⟨hγlt, by omega⟩
  have hL'' : tauSeqCase3 η (nu k n r t' L') L' = L := by
    have hL'w_eq : L'.width = L.width + 1 := tauSeqCase1_width hcond
    rw [hν']
    apply LatticeSequence.ext_entry
    · rw [tauSeqCase3_width hcond3, hL'w_eq]; omega
    · intro j hj
      have hj' : j ≤ L'.width := by rw [tauSeqCase3_width hcond3] at hj; omega
      rw [tauSeqCase3_entry hcond3 hj']
      have h1 : 1 ≤ L.entry (g + 1) := by omega
      have h2 : 2 ≤ L.entry (η + 1) := by
        have hle1 : L.entry (g + 1) ≤ L.entry η := L.entry_mono (by omega) (by omega)
        have hω1' : 1 ≤ L.omega η := hω1
        rw [LatticeSequence.omega_def] at hω1'
        omega
      split_ifs with hjg hjη
      · have he1 := tauSeqCase1_entry hcond (by omega : j ≤ L.width + 2)
        rwa [ite_eq_left hjg] at he1
      · have he1 := tauSeqCase1_entry hcond (by omega : j ≤ L.width + 2)
        rw [ite_eq_right hjg, ite_eq_left hjη] at he1
        have hlej : 1 ≤ L.entry j :=
          le_trans h1 (L.entry_mono (by omega : g + 1 ≤ j) (by omega))
        rw [he1]; omega
      · have he1 := tauSeqCase1_entry hcond (by omega : j + 1 ≤ L.width + 2)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at he1
        have hlej : 2 ≤ L.entry j :=
          le_trans h2 (L.entry_mono (by omega : η + 1 ≤ j) (by omega))
        simp only [Nat.add_sub_cancel] at he1
        rw [he1]; omega
  have ht'' : tableauDiagDown t' = t := tableauDiagDown_tableauCons t a
  exact ⟨hτ ▸ hmem', by rw [hτ, hτ2, ht'', hL''], hτ ▸ tableauCons_sign t a⟩

private lemma tau_case3_props {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r)
    (hμ : r * L.omega (r * k + n + 1) ≤ L.mu (r * k + n + 1))
    (hsh : t.shape ≠ [])
    (hγ : L.gamma (r * k + n + 1) ≤ (nu k n r t L : ℤ))
    (hr2 : t.rowSize 0 = 2) :
    tau k n r (t, L) ∈ labeledLatticeSequences k n r ∧
      tau k n r (tau k n r (t, L)) = (t, L) ∧
      (tau k n r (t, L)).1.sign = -t.sign := by
  have hsum : t.shape.sum ≤ k := shape_sum_le_of_mem hx
  have hweq := width_eq_of_mem hx
  have hheq := height_eq_of_mem hx
  have hne : t.rows ≠ [] := t.rows_ne_nil_of_two_le_rowSize (by omega)
  have hr : 1 ≤ r := one_le_r_of_rows_ne_nil hx hne
  have h2sum := two_le_shape_sum_of_rows_ne_nil hx hne
  have hfl : t.firstLabel < r := firstLabel_lt_of_rows_ne_nil hx hne
  let η := r * k + n + 1
  let ν := nu k n r t L
  let t' := tableauDiagDown t
  let L' := tauSeqCase3 η ν L
  have hγ_eta : L.gamma η ≤ (ν : ℤ) := hγ
  have hνlt : ν < η := nu_lt_eta hx hne
  have hlen1 : 1 ≤ t.shape.length := List.length_pos_iff.mpr hsh
  have hcond : ν < η ∧ η + 1 ≤ L.width := ⟨hνlt, by rw [hweq]; omega⟩
  have hτ : tau k n r (t, L) = (t', L') := tau_eq_case3 k n r hμ hsh hγ hr2
  have hhead : t.shape.headD 0 = 2 := (shape_headD_eq_rowSize t).trans hr2
  have hα' : t'.shape ∈ boundedCompositions k r := by
    rw [tableauDiagDown_shape]
    exact compDiagDown_mem_boundedCompositions (mem_labeledLatticeSequences_iff.mp hx).1 hsh
  have ht' : t' ∈ labeledTableaux t'.shape r := by
    rw [tableauDiagDown_shape]
    exact tableauDiagDown_mem_labeledTableaux (mem_labeledLatticeSequences_iff.mp hx).2.1
  have hLw' : L'.width = η + t'.shape.length := by
    rw [tauSeqCase3_width hcond, hweq, tableauDiagDown_shape,
      compDiagDown_length_of_head_le_two hsh (by omega)]
    omega
  have hL'w_eq : L'.width = L.width - 1 := tauSeqCase3_width hcond
  have hLh' : L'.height = k - t'.shape.sum := by
    have he := tauSeqCase3_entry hcond (le_refl L.width)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at he
    change L'.entry L.width = L.entry (L.width + 1) + 2 at he
    rw [← L'.entry_width_add_one, hL'w_eq,
      show L.width - 1 + 1 = L.width by have := hcond.2; omega,
      he, L.entry_width_add_one, hheq, tableauDiagDown_shape,
      compDiagDown_sum_of_head_eq_two hhead]
    omega
  have hmem' : (t', L') ∈ labeledLatticeSequences k n r :=
    mem_labeledLatticeSequences_iff.mpr ⟨hα', ht',
      (mem_latticeSequences_iff L' (η + t'.shape.length) (k - t'.shape.sum)).mpr ⟨hLw', hLh'⟩⟩
  have hω' : L.omega η + 1 ≤ L'.omega η := by
    have h1 := tauSeqCase3_entry hcond (by rw [hweq]; omega : η ≤ L.width)
    rw [ite_eq_right (by omega), ite_eq_left le_rfl] at h1
    have h2 := tauSeqCase3_entry hcond (by rw [hweq]; omega : η + 1 ≤ L.width)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
    change L'.entry η = L.entry η + 1 at h1
    change L'.entry (η + 1) = L.entry (η + 2) + 2 at h2
    have hle1 := L.entry_mono (by omega : η ≤ η + 1) (by rw [hweq]; omega)
    have hle2 := L.entry_mono (by omega : η + 1 ≤ η + 2) (by rw [hweq]; omega)
    rw [LatticeSequence.omega_def, LatticeSequence.omega_def, h1, h2]
    omega
  have hgm' := gamma_eq_mu_eq_of_shiftAdd (by rw [hweq]; omega : η ≤ L.width + 1)
    (by rw [hLw']; omega : η ≤ L'.width + 1) hνlt hγ_eta
    (fun j hj ↦ by
      have he := tauSeqCase3_entry hcond (by rw [hweq]; omega : j ≤ L.width)
      by_cases hjν : j ≤ ν
      · rw [he, ite_eq_left hjν, ite_eq_left hjν]
      · rw [he, ite_eq_right hjν, ite_eq_left hj, ite_eq_right hjν])
  have hμ' : L'.mu η = r * L.omega η + t.firstLabel := by
    have hadd : ν + r * L.omega η + t.firstLabel = r * k + n := nu_add_eq hx hne
    rw [hgm'.2]; omega
  have hlt' : L'.mu η < r * L'.omega η := by
    rw [hμ']
    have hm1 : r * L.omega η + r ≤ r * L'.omega η := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left r hω'
    omega
  have hτ2 : tau k n r (t', L') =
      (tableauCons t' (L'.mu η % r),
        tauSeqCase1 η (L'.gamma η).toNat (L'.mu η / r) L') :=
    tau_eq_case1 k n r hlt'
  have hdiv' : L'.mu η / r = L.omega η := by
    rw [hμ', add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hfl, zero_add]
  have hmod' : L'.mu η % r = t.firstLabel := by
    rw [hμ', add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfl]
  have hgam_nat' : (L'.gamma η).toNat = ν := by rw [hgm'.1]; simp
  have hcond1 :
      ν < η ∧ η ≤ L'.width ∧ L'.entry ν < L'.entry (ν + 1) ∧ L.omega η + 1 ≤ L'.omega η := by
    have h1 := tauSeqCase3_entry hcond (by rw [hweq]; omega : ν ≤ L.width)
    rw [ite_eq_left le_rfl] at h1
    have h2 := tauSeqCase3_entry hcond (by rw [hweq]; omega : ν + 1 ≤ L.width)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h2
    change L'.entry ν = L.entry ν at h1
    change L'.entry (ν + 1) = L.entry (ν + 1) + 1 at h2
    have hle := L.entry_mono (by omega : ν ≤ ν + 1) (by rw [hweq]; omega)
    exact ⟨hνlt, by rw [hLw']; omega, by omega, hω'⟩
  have ht'' : tableauCons t' (L'.mu η % r) = t := by
    rw [hmod']; exact tableauCons_tableauDiagDown hr2
  have hL'' : tauSeqCase1 η (L'.gamma η).toNat (L'.mu η / r) L' = L := by
    rw [hgam_nat', hdiv']
    apply LatticeSequence.ext_entry
    · rw [tauSeqCase1_width hcond1, hL'w_eq]; have hw1 : η + 1 ≤ L.width := hcond.2; omega
    · intro j hj
      have hj' : j ≤ L'.width + 2 := by rw [tauSeqCase1_width hcond1] at hj; exact hj
      have hw1 : η + 1 ≤ L.width := hcond.2
      rw [tauSeqCase1_entry hcond1 hj']
      split_ifs with hjν hjη hj1
      · have he3 := tauSeqCase3_entry hcond (by omega : j ≤ L.width)
        rwa [ite_eq_left hjν] at he3
      · have he3 := tauSeqCase3_entry hcond (by omega : j ≤ L.width)
        rw [ite_eq_right hjν, ite_eq_left hjη] at he3; rw [he3]; omega
      · subst hj1
        have he3 := tauSeqCase3_entry hcond (by omega : η ≤ L.width)
        rw [ite_eq_right (by omega), ite_eq_left le_rfl] at he3
        rw [he3, show L.entry η + 1 - 1 + L.omega η = L.entry η + L.omega η by omega,
          L.omega_add_entry (by omega)]
      · have he3 := tauSeqCase3_entry hcond (by omega : j - 1 ≤ L.width)
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at he3
        rw [he3, show j - 1 + 1 = j by omega]; omega
  exact ⟨hτ ▸ hmem', by rw [hτ, hτ2, ht'', hL''], hτ ▸ tableauDiagDown_sign (by omega)⟩

private lemma tau_case4_props {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r)
    (hμ : r * L.omega (r * k + n + 1) ≤ L.mu (r * k + n + 1))
    (hsh : t.shape ≠ [])
    (hγ : L.gamma (r * k + n + 1) ≤ (nu k n r t L : ℤ))
    (hr2 : 2 < t.rowSize 0) :
    tau k n r (t, L) ∈ labeledLatticeSequences k n r ∧
      tau k n r (tau k n r (t, L)) = (t, L) ∧
      (tau k n r (t, L)).1.sign = -t.sign := by
  have hsum := shape_sum_le_of_mem hx
  have hweq := width_eq_of_mem hx
  have hheq := height_eq_of_mem hx
  have hne : t.rows ≠ [] := t.rows_ne_nil_of_two_le_rowSize (by omega)
  have hr : 1 ≤ r := one_le_r_of_rows_ne_nil hx hne
  have hfl : t.firstLabel < r := firstLabel_lt_of_rows_ne_nil hx hne
  let η := r * k + n + 1
  let ν := nu k n r t L
  let t' := tableauDiagDown t
  let L' := tauSeqCase4 ν L
  have hγ_eta : L.gamma η ≤ (ν : ℤ) := hγ
  have hνlt : ν < η := nu_lt_eta hx hne
  have hcond : ν ≤ L.width := by rw [hweq]; omega
  have hτ : tau k n r (t, L) = (t', L') := tau_eq_case4 k n r hμ hsh hγ hr2
  have hhead : 2 < t.shape.headD 0 := (shape_headD_eq_rowSize t).symm ▸ hr2
  have h3sum : 3 ≤ t.shape.sum := by
    rcases h : t.shape with _ | ⟨a, as⟩
    · exact absurd h hsh
    · simp only [h, List.headD_cons] at hhead; simp only [List.sum_cons]; omega
  have hα' : t'.shape ∈ boundedCompositions k r := by
    rw [tableauDiagDown_shape]
    exact compDiagDown_mem_boundedCompositions (mem_labeledLatticeSequences_iff.mp hx).1 hsh
  have ht' : t' ∈ labeledTableaux t'.shape r := by
    rw [tableauDiagDown_shape]
    exact tableauDiagDown_mem_labeledTableaux (mem_labeledLatticeSequences_iff.mp hx).2.1
  have hLw' : L'.width = η + t'.shape.length := by
    rw [tauSeqCase4_width hcond, hweq, tableauDiagDown_shape,
      compDiagDown_length_of_two_lt_head hhead]
  have hLh' : L'.height = k - t'.shape.sum := by
    have he := tauSeqCase4_entry hcond (le_refl (L.width + 1))
    rw [ite_eq_right (by omega)] at he
    change L'.entry (L.width + 1) = L.entry (L.width + 1) + 1 at he
    rw [← L'.entry_width_add_one, tauSeqCase4_width hcond, he, L.entry_width_add_one,
      hheq, tableauDiagDown_shape, compDiagDown_sum_of_two_lt_head hhead]
    omega
  have hmem' : (t', L') ∈ labeledLatticeSequences k n r :=
    mem_labeledLatticeSequences_iff.mpr ⟨hα', ht',
      (mem_latticeSequences_iff L' (η + t'.shape.length) (k - t'.shape.sum)).mpr ⟨hLw', hLh'⟩⟩
  have hω' : L'.omega η = L.omega η := by
    have h1 := tauSeqCase4_entry hcond (by rw [hweq]; omega : η ≤ L.width + 1)
    rw [ite_eq_right (by omega)] at h1
    have h2 := tauSeqCase4_entry hcond (by rw [hweq]; omega : η + 1 ≤ L.width + 1)
    rw [ite_eq_right (by omega)] at h2
    change L'.entry η = L.entry η + 1 at h1
    change L'.entry (η + 1) = L.entry (η + 1) + 1 at h2
    rw [LatticeSequence.omega_def, LatticeSequence.omega_def, h1, h2]; omega
  have hgm' := gamma_eq_mu_eq_of_shiftAdd (by rw [hweq]; omega : η ≤ L.width + 1)
    (by rw [hLw']; omega : η ≤ L'.width + 1) hνlt hγ_eta
    (fun j hj ↦ tauSeqCase4_entry hcond (by rw [hweq]; omega : j ≤ L.width + 1))
  have hμ' : L'.mu η = r * L.omega η + t.firstLabel := by
    have hadd : ν + r * L.omega η + t.firstLabel = r * k + n := nu_add_eq hx hne
    rw [hgm'.2]; omega
  have hμge' : r * L'.omega η ≤ L'.mu η := by rw [hω', hμ']; omega
  have hsh' : t'.shape ≠ [] := by
    rw [tableauDiagDown_shape, ← List.length_pos_iff, compDiagDown_length_of_two_lt_head hhead]
    exact List.length_pos_iff.mpr hsh
  have hne' : t'.rows ≠ [] := fun h0 ↦ hsh' (by simp [t'.shape_def, h0])
  have hν_lt' : nu k n r t' L' < ν := by
    have hadd1 : ν + r * L.omega η + t.firstLabel = r * k + n := nu_add_eq hx hne
    have hadd2 : nu k n r t' L' + r * L'.omega η + t'.firstLabel = r * k + n :=
      nu_add_eq hmem' hne'
    have hfl_lt : t.firstLabel < t'.firstLabel := firstLabel_lt_tableauDiagDown_firstLabel hr2
    rw [hω'] at hadd2; omega
  have hγgt' : (nu k n r t' L' : ℤ) < L'.gamma η := by rw [hgm'.1]; omega
  have hτ2 : tau k n r (t', L') =
      (tableauInsertFirst t' (L'.mu η % r), tauSeqCase5 (L'.gamma η).toNat L') :=
    tau_eq_case5 k n r hμge' hsh' hγgt'
  have hmod' : L'.mu η % r = t.firstLabel := by
    rw [hμ', add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfl]
  have hgam_nat' : (L'.gamma η).toNat = ν := by rw [hgm'.1]; simp
  have hcond5 : ν ≤ L'.width ∧ L'.entry ν < L'.entry (ν + 1) := by
    have h1 := tauSeqCase4_entry hcond (by rw [hweq]; omega : ν ≤ L.width + 1)
    rw [ite_eq_left le_rfl] at h1
    have h2 := tauSeqCase4_entry hcond (by rw [hweq]; omega : ν + 1 ≤ L.width + 1)
    rw [ite_eq_right (by omega)] at h2
    change L'.entry ν = L.entry ν at h1
    change L'.entry (ν + 1) = L.entry (ν + 1) + 1 at h2
    have hle := L.entry_mono (by omega : ν ≤ ν + 1) (by rw [hweq]; omega)
    exact ⟨by rw [tauSeqCase4_width hcond]; exact hcond, by omega⟩
  have ht'' : tableauInsertFirst t' (L'.mu η % r) = t := by
    rw [hmod']; exact tableauInsertFirst_tableauDiagDown hr2
  have hL'' : tauSeqCase5 (L'.gamma η).toNat L' = L := by
    rw [hgam_nat']
    apply LatticeSequence.ext_entry
    · rw [tauSeqCase5_width hcond5, tauSeqCase4_width hcond]
    · intro j hj
      have hj' : j ≤ L.width + 1 := by
        rw [tauSeqCase5_width hcond5, tauSeqCase4_width hcond] at hj; exact hj
      rw [tauSeqCase5_entry hcond5, tauSeqCase4_entry hcond hj']
      split_ifs with hjν <;> omega
  exact ⟨hτ ▸ hmem', by rw [hτ, hτ2, ht'', hL''], hτ ▸ tableauDiagDown_sign (by omega)⟩

private lemma tau_case5_props {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r)
    (hμ : r * L.omega (r * k + n + 1) ≤ L.mu (r * k + n + 1))
    (hsh : t.shape ≠ [])
    (hγ : (nu k n r t L : ℤ) < L.gamma (r * k + n + 1)) :
    tau k n r (t, L) ∈ labeledLatticeSequences k n r ∧
      tau k n r (tau k n r (t, L)) = (t, L) ∧
      (tau k n r (t, L)).1.sign = -t.sign := by
  have hsum := shape_sum_le_of_mem hx
  have hsb := shape_bounds_of_mem hx
  have hweq := width_eq_of_mem hx
  have hheq := height_eq_of_mem hx
  have hne : t.rows ≠ [] := fun h0 ↦ hsh (by simp [t.shape_def, h0])
  have hrow := two_le_rowSize_of_rows_ne_nil hx hne
  have hr : 1 ≤ r := one_le_r_of_rows_ne_nil hx hne
  have hfl : t.firstLabel < r := firstLabel_lt_of_rows_ne_nil hx hne
  let η := r * k + n + 1
  let ν := nu k n r t L
  let g := (L.gamma η).toNat
  let a := L.mu η % r
  let t' := tableauInsertFirst t a
  let L' := tauSeqCase5 g L
  have hμ_eta : r * L.omega η ≤ L.mu η := hμ
  have hγ_eta : (ν : ℤ) < L.gamma η := hγ
  have hν2 : 2 ≤ ν := two_le_nu hx hne
  have hγnonneg : 0 ≤ L.gamma η := by omega
  have hg_gt : ν < g := by omega
  have hg_lt : g < η := by have hlt := L.gamma_lt_eta η; omega
  have hμlt_add : L.mu η < r * L.omega η + t.firstLabel := by
    have hμint := L.mu_int_eq (by rw [hweq]; omega : η ≤ L.width + 1)
    have hadd : ν + r * L.omega η + t.firstLabel = r * k + n := nu_add_eq hx hne
    omega
  have ha_eq : a = L.mu η - r * L.omega η := by
    have hlt_r : L.mu η - r * L.omega η < r := by omega
    calc
      a = L.mu η % r := rfl
      _ = ((L.mu η - r * L.omega η) + r * L.omega η) % r := by congr 1; omega
      _ = (L.mu η - r * L.omega η) % r := Nat.add_mul_mod_self_left _ _ _
      _ = L.mu η - r * L.omega η := Nat.mod_eq_of_lt hlt_r
  have ha_lt_fl : a < t.firstLabel := by omega
  have ha_not_mem : a ∉ t.rowSet 0 := fun hmem ↦ by
    have hle := t.firstLabel_le_of_mem_rowSet hmem; omega
  have har : a < r := lt_trans ha_lt_fl hfl
  have hcond5 : g ≤ L.width ∧ L.entry g < L.entry (g + 1) :=
    ⟨by rw [hweq]; omega, L.entry_lt_succ_of_gamma_nonneg hγnonneg⟩
  have hτ : tau k n r (t, L) = (t', L') := tau_eq_case5 k n r hμ hsh hγ
  have h1h : 1 ≤ L.height := by
    have hlt := hcond5.2; have hle := L.entry_le_height (g + 1); omega
  have hhead_lt : t.shape.headD 0 < r + 1 := by
    by_contra hge
    have hhd := shape_headD_eq_rowSize t
    have hcard : (t.rowSet 0).card = r := by
      have hrs := t.rowSize_eq_card_add_one (List.length_pos_iff.mpr hne); omega
    have hsub : t.rowSet 0 ⊆ Finset.range r := fun x hx0 ↦ by
      rw [Finset.mem_range]
      rcases t with ⟨_ | ⟨s, rest⟩⟩
      · exact absurd rfl hne
      · rw [LabeledTableau.rowSet_zero_cons] at hx0
        exact (mem_labeledTableaux_iff.mp (mem_labeledLatticeSequences_iff.mp hx).2.1).2
          s List.mem_cons_self x hx0
    have heq_range : t.rowSet 0 = Finset.range r :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    have h0mem : 0 ∈ t.rowSet 0 := by rw [heq_range, Finset.mem_range]; exact hr
    have h0le := t.firstLabel_le_of_mem_rowSet h0mem
    omega
  have hα' : t'.shape ∈ boundedCompositions k r := by
    rw [mem_boundedCompositions_iff, tableauInsertFirst_shape ha_not_mem,
      compRight_sum_of_ne_nil hsh]
    refine ⟨by rw [hheq] at h1h; omega, fun b hb ↦ ?_⟩
    rcases hsh_eq : t.shape with _ | ⟨c, cs⟩
    · exact absurd hsh_eq hsh
    · rw [hsh_eq, compRight_cons, List.mem_cons] at hb
      rcases hb with rfl | hb
      · have hhd : t.shape.headD 0 = c := by simp [hsh_eq]
        have hbd := hsb c (hsh_eq ▸ List.mem_cons_self)
        omega
      · exact hsb b (hsh_eq ▸ List.mem_cons_of_mem c hb)
  have ht' : t' ∈ labeledTableaux t'.shape r := by
    rw [tableauInsertFirst_shape ha_not_mem]
    exact tableauInsertFirst_mem_labeledTableaux (mem_labeledLatticeSequences_iff.mp hx).2.1
      hsh ha_not_mem har
  have hLw' : L'.width = η + t'.shape.length := by
    rw [tauSeqCase5_width hcond5, hweq, tableauInsertFirst_shape ha_not_mem,
      compRight_length]
  have hLh' : L'.height = k - t'.shape.sum := by
    have he := tauSeqCase5_entry hcond5 (j := L.width + 1)
    rw [ite_eq_right (by rw [hweq]; omega)] at he
    change L'.entry (L.width + 1) = L.entry (L.width + 1) - 1 at he
    rw [← L'.entry_width_add_one, tauSeqCase5_width hcond5, he, L.entry_width_add_one,
      hheq, tableauInsertFirst_shape ha_not_mem, compRight_sum_of_ne_nil hsh]
    omega
  have hmem' : (t', L') ∈ labeledLatticeSequences k n r :=
    mem_labeledLatticeSequences_iff.mpr ⟨hα', ht',
      (mem_latticeSequences_iff L' (η + t'.shape.length) (k - t'.shape.sum)).mpr ⟨hLw', hLh'⟩⟩
  have hω' : L'.omega η = L.omega η := by
    have h1 := tauSeqCase5_entry hcond5 (j := η)
    rw [ite_eq_right (by omega)] at h1
    have h2 := tauSeqCase5_entry hcond5 (j := η + 1)
    rw [ite_eq_right (by omega)] at h2
    change L'.entry η = L.entry η - 1 at h1
    change L'.entry (η + 1) = L.entry (η + 1) - 1 at h2
    have hgt1 : 1 ≤ L.entry (g + 1) := by have := hcond5.2; omega
    have hle1 := L.entry_mono (by omega : g + 1 ≤ η) (by rw [hweq]; omega)
    have hle2 := L.entry_mono (by omega : η ≤ η + 1) (by rw [hweq]; omega)
    rw [LatticeSequence.omega_def, LatticeSequence.omega_def, h1, h2]; omega
  have hgm' := gamma_le_mu_ge_of_shiftSub (by rw [hweq]; omega : η ≤ L.width + 1)
    (by rw [hLw']; omega : η ≤ L'.width + 1) hg_lt hcond5.2
    (fun j _ ↦ tauSeqCase5_entry hcond5)
  have hμge' : r * L'.omega η ≤ L'.mu η := by rw [hω']; exact le_trans hμ_eta hgm'.2
  have hsh' : t'.shape ≠ [] := by
    rw [tableauInsertFirst_shape ha_not_mem, ne_eq, compRight_eq_nil_iff]; exact hsh
  have hne' : t'.rows ≠ [] := fun h0 ↦ hsh' (by simp [t'.shape_def, h0])
  have hfl' : t'.firstLabel = a :=
    tableauInsertFirst_firstLabel hne (Or.inl (le_of_lt ha_lt_fl))
  have hν' : nu k n r t' L' = g := by
    have hadd : nu k n r t' L' + r * L'.omega η + t'.firstLabel = r * k + n :=
      nu_add_eq hmem' hne'
    have hμint := L.mu_int_eq (by rw [hweq]; omega : η ≤ L.width + 1)
    rw [hω', hfl', ha_eq] at hadd; omega
  have hγle' : L'.gamma η ≤ (nu k n r t' L' : ℤ) := by
    have hγeq : (g : ℤ) = L.gamma η := Int.toNat_of_nonneg hγnonneg
    have h1 : L'.gamma η ≤ L.gamma η := hgm'.1
    rw [hν']; omega
  have hr2' : 2 < t'.rowSize 0 := by
    rw [tableauInsertFirst_rowSize_zero hne ha_not_mem]; omega
  have hτ2 : tau k n r (t', L') = (tableauDiagDown t', tauSeqCase4 (nu k n r t' L') L') :=
    tau_eq_case4 k n r hμge' hsh' hγle' hr2'
  have hcond4 : g ≤ L'.width := by rw [tauSeqCase5_width hcond5]; exact hcond5.1
  have ht'' : tableauDiagDown t' = t := tableauDiagDown_tableauInsertFirst hrow.1 ha_lt_fl
  have hL'' : tauSeqCase4 (nu k n r t' L') L' = L := by
    rw [hν']
    apply LatticeSequence.ext_entry
    · rw [tauSeqCase4_width hcond4, tauSeqCase5_width hcond5]
    · intro j hj
      have hj' : j ≤ L.width + 1 := by
        rw [tauSeqCase4_width hcond4, tauSeqCase5_width hcond5] at hj; exact hj
      rw [tauSeqCase4_entry hcond4 (by rw [tauSeqCase5_width hcond5]; exact hj'),
        tauSeqCase5_entry hcond5]
      split_ifs with hjg
      · rfl
      · have hgt1 : 1 ≤ L.entry (g + 1) := by have := hcond5.2; omega
        have hle := L.entry_mono (by omega : g + 1 ≤ j) hj'; omega
  exact ⟨hτ ▸ hmem', by rw [hτ, hτ2, ht'', hL''], hτ ▸ tableauInsertFirst_sign hne ha_not_mem⟩

private lemma tau_not_case2_props {k n r : ℕ} {x : LabeledTableau × LatticeSequence}
    (hx : x ∈ labeledLatticeSequences k n r)
    (hnot2 : ¬ (r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1) ∧ x.1.shape = [])) :
    tau k n r x ∈ labeledLatticeSequences k n r ∧
      tau k n r (tau k n r x) = x ∧
      (tau k n r x).1.sign = -x.1.sign := by
  rcases x with ⟨t, L⟩
  dsimp only at hnot2 ⊢
  by_cases hμ : L.mu (r * k + n + 1) < r * L.omega (r * k + n + 1)
  · exact tau_case1_props hx hμ
  · have hμge : r * L.omega (r * k + n + 1) ≤ L.mu (r * k + n + 1) := Nat.le_of_not_lt hμ
    have hsh : t.shape ≠ [] := fun h0 ↦ hnot2 ⟨hμge, h0⟩
    have hne : t.rows ≠ [] := fun h0 ↦ hsh (by simp [t.shape_def, h0])
    have hrow := two_le_rowSize_of_rows_ne_nil hx hne
    by_cases hγ : L.gamma (r * k + n + 1) ≤ (nu k n r t L : ℤ)
    · by_cases hr2 : t.rowSize 0 = 2
      · exact tau_case3_props hx hμge hsh hγ hr2
      · exact tau_case4_props hx hμge hsh hγ (by omega)
    · exact tau_case5_props hx hμge hsh (Int.lt_of_not_ge hγ)

private lemma neg_one_pow_ne_neg (m : ℕ) : (-1 : ℤ) ^ m ≠ -((-1 : ℤ) ^ m) := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, mul_neg_one]; omega

private lemma tableau_sign_ne_neg (t : LabeledTableau) : t.sign ≠ -t.sign := by
  rw [t.sign_def, compSign_def]
  exact neg_one_pow_ne_neg _

/-- `tau k n r` preserves `labeledLatticeSequences k n r`. -/
theorem tau_mem (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hx : x ∈ labeledLatticeSequences k n r) :
    tau k n r x ∈ labeledLatticeSequences k n r := by
  by_cases h2 : r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1) ∧ x.1.shape = []
  · rwa [tau_eq_case2 k n r h2.1 h2.2]
  · exact (tau_not_case2_props hx h2).1

/-- `tau k n r` is an involution on `labeledLatticeSequences k n r`. -/
theorem tau_tau (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hx : x ∈ labeledLatticeSequences k n r) :
    tau k n r (tau k n r x) = x := by
  by_cases h2 : r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1) ∧ x.1.shape = []
  · rw [tau_eq_case2 k n r h2.1 h2.2, tau_eq_case2 k n r h2.1 h2.2]
  · exact (tau_not_case2_props hx h2).2.1

/-- Characterization of the fixed points of `tau k n r` on `labeledLatticeSequences k n r`. -/
theorem tau_fixed_iff (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hx : x ∈ labeledLatticeSequences k n r) :
    tau k n r x = x ↔ r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1) ∧ x.1.shape = [] := by
  constructor
  · intro hfix
    by_contra hnot2
    have hneg := (tau_not_case2_props hx hnot2).2.2
    rw [hfix] at hneg
    exact tableau_sign_ne_neg x.1 hneg
  · rintro ⟨hμ, hsh⟩
    exact tau_eq_case2 k n r hμ hsh

/-- `tau k n r` reverses the sign on non-fixed elements of `labeledLatticeSequences k n r`. -/
theorem tau_sign_neg (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hx : x ∈ labeledLatticeSequences k n r) (hne : tau k n r x ≠ x) :
    (tau k n r x).1.sign = -x.1.sign := by
  have hnot2 : ¬ (r * x.2.omega (r * k + n + 1) ≤ x.2.mu (r * k + n + 1) ∧ x.1.shape = []) := by
    intro h2
    exact hne ((tau_fixed_iff k n r hx).mpr h2)
  exact (tau_not_case2_props hx hnot2).2.2

/-- Every fixed point of `tau k n r` in `labeledLatticeSequences k n r` has sign `1`. -/
theorem sign_eq_one_of_tau_eq_self (k n r : ℕ) {x : LabeledTableau × LatticeSequence}
    (hx : x ∈ labeledLatticeSequences k n r) (hfix : tau k n r x = x) :
    x.1.sign = 1 := by
  have hsh := ((tau_fixed_iff k n r hx).mp hfix).2
  rw [x.1.sign_def, hsh, compSign_nil]

/-- `tau k n r` is a sign-reversing involution on `labeledLatticeSequences k n r` with weight
`fun x ↦ x.1.sign`. -/
theorem tau_isSignReversingInvolution (k n r : ℕ) :
    IsSignReversingInvolution (labeledLatticeSequences k n r) (fun x ↦ x.1.sign) (tau k n r) :=
  ⟨fun _ hx ↦ tau_mem k n r hx, fun _ hx ↦ tau_tau k n r hx,
    fun _ hx hne ↦ tau_sign_neg k n r hx hne⟩

end Papers.arxiv_2506_16463
