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

public import Papers.arxiv_2506_16463.LatticeSequences

/-!
# Fixed-Point Bijection for Lattice Sequences

This module formalizes the fixed-point bijection and cardinality formula from Section 2.4
(Lemma `\label{Fixed Points}`) of Molly Lynch and Michael Weselcouch, *Generalized Hockey Stick
Theorem* (`arXiv:2506.16463`). All results are proved under standard Lean axioms.

## Main declarations

* `fixedPointEquivLatticeSequences`: Explicit equivalence between
  `{L \in \mathcal{L}(\eta, k) \mid r \omega_\eta(L) \le \mu_\eta(L), \omega_\eta(L) = k - i}`
  (where `\eta = r k + n + 1`) and `\mathcal{L}(r i + n, i)`.
* `fixedPointEquivLatticeSequences_apply_entries`,
  `fixedPointEquivLatticeSequences_symm_apply_entries`: Entry-level forward and inverse formulas.
* `card_fixedPointLatticeSequences`: Binomial cardinality formula `\binom{(r+1)i+n}{i}` for the
  fixed-point subset of `\mathcal{L}(r k + n + 1, k)`.
* `card_fixedPointLatticeSequences_int`: Equivalent integer-subtraction formulation using
  `(k : ℤ) - (i : ℤ)` under `i ≤ k`.

## Source correspondence

* Section 2.4, Lemma `\label{Fixed Points}`: `fixedPointEquivLatticeSequences`,
  `fixedPointEquivLatticeSequences_apply_entries`,
  `fixedPointEquivLatticeSequences_symm_apply_entries`, `card_fixedPointLatticeSequences`,
  `card_fixedPointLatticeSequences_int`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

private theorem LatticeSequence.list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### Fixed-point bijection and cardinality -/

/-- Explicit bijection between fixed-point lattice sequences
`{L \in \mathcal{L}(\eta, k) \mid r \omega_\eta(L) \le \mu_\eta(L), \omega_\eta(L) = k - i}`
(where `\eta = r k + n + 1`) and `\mathcal{L}(r i + n, i)`. -/
def fixedPointEquivLatticeSequences (r k n i : ℕ) (hi : i ≤ k) :
    {L : LatticeSequence //
        L ∈ {L ∈ latticeSequences (r * k + n + 1) k |
          r * L.omega (r * k + n + 1) ≤ L.mu (r * k + n + 1) ∧
          L.omega (r * k + n + 1) = k - i}} ≃
      {L' : LatticeSequence // L' ∈ latticeSequences (r * i + n) i} where
  toFun
    | ⟨L, hL⟩ =>
      let η := r * k + n + 1
      let η' := r * i + n + 1
      have hL' := Finset.mem_filter.mp hL
      have hmem : L ∈ latticeSequences η k := hL'.1
      have hcond := hL'.2
      have hwh : L.width = η ∧ L.height = k := (mem_latticeSequences_iff L η k).mp hmem
      have hηle : η ≤ L.width + 1 := by omega
      have hη'le : η' ≤ η := by
        have : r * i ≤ r * k := Nat.mul_le_mul_left r hi
        omega
      have hL_eta : L.entry η = i := by
        have hω : L.omega η = k - i := hcond.2
        have hk : L.entry (η + 1) = k := by rw [← hwh.1, L.entry_width_add_one, hwh.2]
        have hle : L.entry η ≤ k := by
          rw [← hk]
          exact L.entry_mono (by omega : η ≤ η + 1) (by omega)
        rw [LatticeSequence.omega_def, hk] at hω
        omega
      have hL_const : ∀ j, η' ≤ j → j ≤ η → L.entry j = i := fun j hj1 hj2 ↦ by
        have hmul : r * (k - i) ≤ L.mu η := by rw [← hcond.2]; exact hcond.1
        have hrk : r * k = r * i + r * (k - i) := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hi]
        have hlo : η - L.mu η ≤ j := by omega
        rw [L.entry_eq_of_sub_mu_le hηle hlo hj2, hL_eta]
      let L' : LatticeSequence :=
        { entries := L.subseq 0 η'
          two_le_length := by
            rw [L.subseq_zero_length (by omega)]
            omega
          head_eq_zero := by
            have hne : L.entries ≠ [] := by intro h; have := L.two_le_length; simp [h] at this
            rw [List.head_eq_getElem]
            simp only [LatticeSequence.subseq_def, List.drop_zero, List.getElem_take]
            rw [← List.head_eq_getElem hne, L.head_eq_zero]
          monotone := by
            rw [LatticeSequence.subseq_def, List.drop_zero]
            exact L.monotone.take }
      have hL'w : L'.width = r * i + n := by
        rw [LatticeSequence.width_def, L.subseq_zero_length (by omega)]
        omega
      have hL'h : L'.height = i := by
        rw [← L'.entry_width_add_one, hL'w]
        change L'.entry η' = i
        rw [LatticeSequence.entry_def]
        dsimp only [L']
        rw [L.getD_subseq_zero le_rfl]
        exact hL_const η' le_rfl hη'le
      ⟨L', (mem_latticeSequences_iff L' (r * i + n) i).mpr ⟨hL'w, hL'h⟩⟩
  invFun
    | ⟨L', hL'⟩ =>
      let η := r * k + n + 1
      let η' := r * i + n + 1
      have hwh' : L'.width = r * i + n ∧ L'.height = i :=
        (mem_latticeSequences_iff L' (r * i + n) i).mp hL'
      have hlen' : L'.entries.length = η' + 1 := by
        rw [L'.entries_length_eq, hwh'.1]
      have hrk : r * k = r * i + r * (k - i) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hi]
      let tail := List.replicate (r * (k - i)) i ++ [k]
      have htail_pw : tail.Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_singleton _ _, ?_⟩
        intro x hx y hy
        rw [List.mem_replicate] at hx
        rw [List.mem_singleton] at hy
        rw [hx.2, hy]
        exact hi
      let L : LatticeSequence :=
        { entries := L'.entries ++ tail
          two_le_length := by
            have := L'.two_le_length
            simp only [List.length_append]
            omega
          head_eq_zero := by
            have hpos : 0 < L'.entries.length := by have := L'.two_le_length; omega
            have hne : L'.entries ≠ [] := by intro h; simp [h] at hpos
            rw [List.head_eq_getElem, List.getElem_append_left hpos, ← List.head_eq_getElem hne]
            exact L'.head_eq_zero
          monotone := by
            rw [List.pairwise_append]
            refine ⟨L'.monotone, htail_pw, ?_⟩
            intro x hx y hy
            have hxi : x ≤ i := by rw [← hwh'.2]; exact L'.mem_entries_le_height hx
            simp only [tail, List.mem_append, List.mem_replicate, List.mem_singleton] at hy
            rcases hy with ⟨_, rfl⟩ | rfl
            · exact hxi
            · exact le_trans hxi hi }
      have hlenL : L.entries.length = η + 2 := by
        simp [L, tail, hlen', η, η']
        omega
      have hLw : L.width = η := by
        rw [LatticeSequence.width_def, hlenL]
        omega
      have hLh : L.height = k := by
        have hnet : tail ≠ [] := by simp [tail]
        rw [LatticeSequence.height_def]
        dsimp only [L]
        rw [List.getLast_append_of_ne_nil _ hnet]
        simp [tail]
      have hL_entry_le : ∀ j ≤ η', L.entry j = L'.entry j := fun j hj ↦ by
        have hjlt : j < L'.entries.length := by omega
        have hjltL : j < L.entries.length := by simp [L]; omega
        rw [L.entry_eq_getElem hjltL, L'.entry_eq_getElem hjlt]
        exact List.getElem_append_left hjlt
      have hL_entry_mid : ∀ j, η' ≤ j → j ≤ η → L.entry j = i := fun j hj1 hj2 ↦ by
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
        · rw [hL_entry_le η' le_rfl, show η' = L'.width + 1 by omega, L'.entry_width_add_one,
            hwh'.2]
        · have hjltL : j < L.entries.length := by rw [hlenL]; omega
          rw [L.entry_eq_getElem hjltL]
          dsimp only [L, tail]
          have hge : L'.entries.length ≤ j := by omega
          rw [List.getElem_append_right hge]
          have hsub : j - L'.entries.length < (List.replicate (r * (k - i)) i).length := by
            rw [List.length_replicate, hlen']
            omega
          rw [List.getElem_append_left hsub, List.getElem_replicate]
      have hL_eta : L.entry η = i := hL_entry_mid η (by omega) le_rfl
      have hL_eta1 : L.entry (η + 1) = k := by
        rw [← hLw, L.entry_width_add_one, hLh]
      have hL_omega : L.omega η = k - i := by
        rw [LatticeSequence.omega_def, hL_eta, hL_eta1]
      have hL_mu : r * L.omega η ≤ L.mu η := by
        rw [hL_omega, LatticeSequence.mu_def]
        dsimp only
        split_ifs with h
        · have hmem := (mem_ascentSetList_subseq_zero L (by omega)).mp (Finset.max'_mem _ h)
          set m := (ascentSetList (L.subseq 0 η)).max' h
          have hmle : m < η' := by
            by_contra hmge
            have hm1 : η' ≤ m := Nat.le_of_not_lt hmge
            have h1 := hL_entry_mid m hm1 (Nat.le_of_lt hmem.1)
            have h2 := hL_entry_mid (m + 1) (by omega) hmem.1
            have hlt := hmem.2
            omega
          omega
        · omega
      ⟨L, Finset.mem_filter.mpr
        ⟨(mem_latticeSequences_iff L η k).mpr ⟨hLw, hLh⟩, hL_mu, hL_omega⟩⟩
  left_inv := by
    rintro ⟨L, hL⟩
    ext1
    have hL' := Finset.mem_filter.mp hL
    have hwh : L.width = r * k + n + 1 ∧ L.height = k :=
      (mem_latticeSequences_iff L (r * k + n + 1) k).mp hL'.1
    have hηle : r * k + n + 1 ≤ L.width + 1 := by omega
    have hrk : r * k = r * i + r * (k - i) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hi]
    have hη'le : r * i + n + 1 ≤ L.width + 1 := by omega
    have hL_eta : L.entry (r * k + n + 1) = i := by
      have hω : L.omega (r * k + n + 1) = k - i := hL'.2.2
      have hk : L.entry (r * k + n + 1 + 1) = k := by
        rw [← hwh.1, L.entry_width_add_one, hwh.2]
      have hle : L.entry (r * k + n + 1) ≤ k := by
        calc
          L.entry (r * k + n + 1) ≤ L.entry (r * k + n + 1 + 1) :=
            L.entry_mono (by omega : r * k + n + 1 ≤ r * k + n + 1 + 1) (by omega)
          _ = k := hk
      rw [LatticeSequence.omega_def, hk] at hω
      omega
    have hL_const : ∀ j, r * i + n + 1 ≤ j → j ≤ r * k + n + 1 → L.entry j = i :=
      fun j hj1 hj2 ↦ by
        have hmul : r * (k - i) ≤ L.mu (r * k + n + 1) := by rw [← hL'.2.2]; exact hL'.2.1
        have hlo : r * k + n + 1 - L.mu (r * k + n + 1) ≤ j := by omega
        rw [L.entry_eq_of_sub_mu_le hηle hlo hj2, hL_eta]
    have hpre : (L.subseq 0 (r * i + n + 1)).length = r * i + n + 2 :=
      L.subseq_zero_length hη'le
    apply LatticeSequence.ext_entry
    · rw [LatticeSequence.width_def]
      dsimp only
      simp only [List.length_append, hpre, List.length_replicate, List.length_singleton, hwh.1]
      omega
    · intro j hj
      have hj' : j ≤ r * k + n + 2 := by
        rw [LatticeSequence.width_def] at hj
        dsimp only at hj
        simp only [List.length_append, hpre, List.length_replicate, List.length_singleton] at hj
        omega
      rw [LatticeSequence.entry_def]
      dsimp only
      have htot : (L.subseq 0 (r * i + n + 1) ++
          (List.replicate (r * (k - i)) i ++ [k])).length = r * k + n + 3 := by
        simp [hpre]
        omega
      have hjltL : j < (L.subseq 0 (r * i + n + 1) ++
          (List.replicate (r * (k - i)) i ++ [k])).length := by
        omega
      rw [LatticeSequence.list_getD_eq_getElem hjltL]
      by_cases h1 : j ≤ r * i + n + 1
      · have hjlt : j < (L.subseq 0 (r * i + n + 1)).length := by omega
        rw [List.getElem_append_left hjlt, ← LatticeSequence.list_getD_eq_getElem hjlt,
          L.getD_subseq_zero h1]
      · by_cases h2 : j ≤ r * k + n + 1
        · have hge : (L.subseq 0 (r * i + n + 1)).length ≤ j := by omega
          have hsub : j - (L.subseq 0 (r * i + n + 1)).length <
              (List.replicate (r * (k - i)) i).length := by
            rw [List.length_replicate]
            omega
          rw [List.getElem_append_right hge, List.getElem_append_left hsub,
            List.getElem_replicate]
          exact (hL_const j (by omega) h2).symm
        · have hj_eq : j = r * k + n + 2 := by omega
          subst hj_eq
          have hge : (L.subseq 0 (r * i + n + 1)).length ≤ r * k + n + 2 := by omega
          have hge2 : (List.replicate (r * (k - i)) i).length ≤
              r * k + n + 2 - (L.subseq 0 (r * i + n + 1)).length := by
            rw [List.length_replicate]
            omega
          rw [List.getElem_append_right hge, List.getElem_append_right hge2]
          simp only [List.length_replicate, hpre]
          have hidx : r * k + n + 2 - (r * i + n + 2) - r * (k - i) = 0 := by omega
          simp only [hidx, List.getElem_singleton]
          rw [show r * k + n + 2 = L.width + 1 by omega, L.entry_width_add_one, hwh.2]
  right_inv := by
    rintro ⟨L', hL'⟩
    ext1
    have hwh' : L'.width = r * i + n ∧ L'.height = i :=
      (mem_latticeSequences_iff L' (r * i + n) i).mp hL'
    have hlen' : L'.entries.length = r * i + n + 2 := by
      rw [L'.entries_length_eq, hwh'.1]
    have hrk : r * k = r * i + r * (k - i) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hi]
    apply LatticeSequence.ext_entry
    · rw [LatticeSequence.width_def]
      dsimp only
      simp only [LatticeSequence.subseq_def, List.drop_zero, List.length_take,
        List.length_append, List.length_replicate, List.length_singleton, hlen']
      omega
    · intro j hj
      have hj' : j ≤ r * i + n + 1 := by
        rw [LatticeSequence.width_def] at hj
        dsimp only at hj
        simp only [LatticeSequence.subseq_def, List.drop_zero, List.length_take,
          List.length_append, List.length_replicate, List.length_singleton, hlen'] at hj
        omega
      have hjlt : j < L'.entries.length := by omega
      rw [LatticeSequence.entry_def]
      dsimp only
      simp only [LatticeSequence.subseq_def, List.drop_zero, Nat.sub_zero]
      have hjlt' : j < ((L'.entries ++ (List.replicate (r * (k - i)) i ++ [k])).take
          (r * i + n + 1 + 1)).length := by
        simp [hlen']
        omega
      rw [LatticeSequence.list_getD_eq_getElem hjlt', List.getElem_take,
        List.getElem_append_left hjlt, ← L'.entry_eq_getElem hjlt]

@[simp]
theorem fixedPointEquivLatticeSequences_apply_entries (r k n i : ℕ) (hi : i ≤ k)
    (L : LatticeSequence)
    (hL : L ∈ {L ∈ latticeSequences (r * k + n + 1) k |
      r * L.omega (r * k + n + 1) ≤ L.mu (r * k + n + 1) ∧
      L.omega (r * k + n + 1) = k - i}) :
    ((fixedPointEquivLatticeSequences r k n i hi ⟨L, hL⟩).1).entries =
      L.subseq 0 (r * i + n + 1) := rfl

@[simp]
theorem fixedPointEquivLatticeSequences_symm_apply_entries (r k n i : ℕ) (hi : i ≤ k)
    (L' : LatticeSequence) (hL' : L' ∈ latticeSequences (r * i + n) i) :
    (((fixedPointEquivLatticeSequences r k n i hi).symm ⟨L', hL'⟩).1).entries =
      L'.entries ++ (List.replicate (r * (k - i)) i ++ [k]) := rfl

/-- Cardinality of the fixed-point set in `\mathcal{L}(r k + n + 1, k)`. -/
theorem card_fixedPointLatticeSequences (r k n i : ℕ) (hi : i ≤ k) :
    let η := r * k + n + 1
    ({L ∈ latticeSequences η k | r * L.omega η ≤ L.mu η ∧ L.omega η = k - i}).card =
      ((r + 1) * i + n).choose i := by
  intro η
  let e := fixedPointEquivLatticeSequences r k n i hi
  have hcard :
      ({L ∈ latticeSequences η k | r * L.omega η ≤ L.mu η ∧ L.omega η = k - i}).card =
        (latticeSequences (r * i + n) i).card :=
    Finset.card_bij'
      (fun L hL ↦ (e ⟨L, hL⟩).1)
      (fun L' hL' ↦ (e.symm ⟨L', hL'⟩).1)
      (fun L hL ↦ (e ⟨L, hL⟩).2)
      (fun L' hL' ↦ (e.symm ⟨L', hL'⟩).2)
      (fun L hL ↦ congrArg Subtype.val (e.left_inv ⟨L, hL⟩))
      (fun L' hL' ↦ congrArg Subtype.val (e.right_inv ⟨L', hL'⟩))
  rw [hcard, card_latticeSequences, ← Nat.choose_symm (by omega : r * i + n ≤ r * i + n + i),
    Nat.add_sub_cancel_left]
  congr 1
  rw [Nat.add_one_mul]
  omega

/-- Cardinality of the fixed-point set in `\mathcal{L}(r k + n + 1, k)` written with integer
subtraction `(k : ℤ) - (i : ℤ)`, matching `k - i` without natural-number subtraction truncation
under `i ≤ k`. -/
theorem card_fixedPointLatticeSequences_int (r k n i : ℕ) (hi : i ≤ k) :
    let η := r * k + n + 1
    ({L ∈ latticeSequences η k |
      r * L.omega η ≤ L.mu η ∧ (L.omega η : ℤ) = (k : ℤ) - (i : ℤ)}).card =
      ((r + 1) * i + n).choose i := by
  intro η
  have hcongr :
      {L ∈ latticeSequences η k |
        r * L.omega η ≤ L.mu η ∧ (L.omega η : ℤ) = (k : ℤ) - (i : ℤ)} =
      {L ∈ latticeSequences η k | r * L.omega η ≤ L.mu η ∧ L.omega η = k - i} := by
    ext L
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hmem, hmu, hω⟩ <;> exact ⟨hmem, hmu, by omega⟩
  rw [hcongr]
  exact card_fixedPointLatticeSequences r k n i hi

end Papers.arxiv_2506_16463
