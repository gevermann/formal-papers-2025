module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.HoleSubshiftDecomp
import Mathlib.Data.Set.Countable

/-!
# Degenerate and Countable Binary Open-Hole Subshifts

This module proves local constancy and countability of degenerate binary open-hole subshifts
(`a 1 = 0` or `b 1 = 1`) and alternating-endpoint subshifts (`\Omega_{(01)^\infty, (10)^\infty}`
and `\Omega_{0110^\infty, 1001^\infty}`), corresponding to the boundary reductions in Section 3 of
Lu, Steiner, and Zou (`arXiv:2509.04227`).

## Main declarations

* `holeShift_eq_zeroSeq_of_zero_zero`, `holeShift_eq_oneSeq_of_one_one`,
  `countable_holeShift_zeroSeq`, `countable_holeShift_oneSeq`,
  `eventually_holeShift_eq_zeroSeq`, `eventually_holeShift_eq_oneSeq`.
* `countable_holeShift_periodicWord_01_10`,
  `holeShift_prependWord_011_100_eq_periodicWord_01_10`,
  `countable_holeShift_prependWord_011_100`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  -  (lines 753--754) and  (line 828): degenerate
    neighborhood constancy and countability of alternating hole subshifts.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fin2_le_one (i : Fin 2) : i ≤ 1 := by
  fin_cases i <;> decide

private theorem fin2_zero_le (i : Fin 2) : 0 ≤ i := by
  fin_cases i <;> decide

private theorem fin2_lt_iff {i j : Fin 2} : i < j ↔ i = 0 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem toLex_lt_toLex_iff {x y : ℕ → Fin 2} :
    toLex x < toLex y ↔ ∃ k : ℕ, (∀ j < k, x j = y j) ∧ x k < y k :=
  Iff.rfl

private theorem not_toLex_lt_iff {x y : ℕ → Fin 2} : ¬ toLex x < toLex y ↔ toLex y ≤ toLex x :=
  not_lt

/-! ### 1. Degenerate and countable hole subshifts -/

/-- When `b 0 = 1`, the degenerate open-hole subshift $\Omega_{0^\infty, \mathbf{b}}$ is
countable. -/
theorem countable_holeShift_zeroSeq {b : ℕ → Fin 2} (hb0 : b 0 = 1) :
    (holeShift zeroSeq b).Countable := by
  have hsub : holeShift zeroSeq b ⊆
      {oneSeq} ∪ range fun k : ℕ ↦ prependWord (List.replicate k 1) zeroSeq := by
    intro x hx
    have hx' := (mem_holeShift_iff_of_zero_one (zeroSeq_apply 0) hb0).mp hx
    by_cases h0 : ∃ k : ℕ, x k = 0
    · classical
      let k := Nat.find h0
      have hk_pre : ∀ j < k, x j = 1 := fun j hj ↦
        (fin2_eq_zero_or_one (x j)).resolve_left (Nat.find_min h0 hj)
      have hsh : shift k x = zeroSeq :=
        toLex_inj.mp (le_antisymm (hx'.1 k (Nat.find_spec h0)) (toLex_zeroSeq_le _))
      have hpref : prefixList x k = List.replicate k 1 :=
        List.ext_getElem (by simp) fun j hj1 _ ↦ by
          simpa using hk_pre j (by simpa using hj1)
      exact .inr ⟨k, by conv_rhs => rw [← prependWord_prefixList_shift x k, hpref, hsh]⟩
    · push Not at h0
      exact .inl (funext fun n ↦ (fin2_eq_zero_or_one (x n)).resolve_left (h0 n))
  exact ((countable_singleton _).union (countable_range _)).mono hsub

/-- When `a 0 = 0`, the degenerate open-hole subshift $\Omega_{\mathbf{a}, 1^\infty}$ is
countable. -/
theorem countable_holeShift_oneSeq {a : ℕ → Fin 2} (ha0 : a 0 = 0) :
    (holeShift a oneSeq).Countable := by
  have heq : holeShift a oneSeq = flipSeq '' holeShift zeroSeq (flipSeq a) := by
    rw [image_flipSeq_holeShift, flipSeq_flipSeq, flipSeq_zeroSeq]
  rw [heq]
  exact (countable_holeShift_zeroSeq (by simp [ha0])).image flipSeq

/-- If $\mathbf{a}$ starts with $00$ and $\mathbf{b}$ starts with $1$, then
$\Omega_{\mathbf{a}, \mathbf{b}} = \Omega_{0^\infty, \mathbf{b}}$. -/
theorem holeShift_eq_zeroSeq_of_zero_zero {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hb0 : b 0 = 1) : holeShift a b = holeShift zeroSeq b := by
  refine Subset.antisymm (fun x hx ↦ ?_) (holeShift_mono (toLex_zeroSeq_le a) le_rfl)
  have hx' := (mem_holeShift_iff_of_zero_one ha0 hb0).mp hx
  refine (mem_holeShift_iff_of_zero_one (zeroSeq_apply 0) hb0).mpr ⟨fun n hxn ↦ ?_, hx'.2⟩
  have hall : ∀ m : ℕ, x (n + m) = 0 := by
    intro m
    induction m with
    | zero => simpa using hxn
    | succ m ih =>
      have hpre : ∀ j < 1, shift (n + m) x j = a j := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        simp [ih, ha0]
      have h1 : shift (n + m) x 1 ≤ a 1 := Pi.apply_le_of_toLex (hx'.1 (n + m) ih) hpre
      rw [ha1, shift_apply, Nat.add_assoc] at h1
      exact le_antisymm h1 (fin2_zero_le _)
  rw [show shift n x = zeroSeq from funext fun m ↦ by rw [shift_apply, hall m, zeroSeq_apply]]

/-- If $\mathbf{a}$ starts with $0$ and $\mathbf{b}$ starts with $11$, then
$\Omega_{\mathbf{a}, \mathbf{b}} = \Omega_{\mathbf{a}, 1^\infty}$. -/
theorem holeShift_eq_oneSeq_of_one_one {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    (hb1 : b 1 = 1) : holeShift a b = holeShift a oneSeq := by
  have heq := holeShift_eq_zeroSeq_of_zero_zero (a := flipSeq b) (b := flipSeq a)
    (by simp [hb0]) (by simp [hb1]) (by simp [ha0])
  ext x
  rw [← mem_holeShift_flipSeq_iff, heq, ← flipSeq_oneSeq, mem_holeShift_flipSeq_iff]

/-- If $\mathbf{a}$ starts with $00$ and $\mathbf{b}$ starts with $1$, then
$\Omega_{\mathbf{a}', \mathbf{b}'} = \Omega_{0^\infty, \mathbf{b}'}$ for all
$(\mathbf{a}', \mathbf{b}')$ in a neighborhood of $(\mathbf{a}, \mathbf{b})$. -/
theorem eventually_holeShift_eq_zeroSeq {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hb0 : b 0 = 1) :
    ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      holeShift p.1 p.2 = holeShift zeroSeq p.2 := by
  have hU : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b), p.1 ∈ wordCylinder [0, 0] := by
    refine ((isOpen_wordCylinder [0, 0]).preimage continuous_fst).mem_nhds ?_
    change a ∈ wordCylinder [0, 0]
    rw [mem_wordCylinder_iff]
    rintro (_ | _ | i) hi
    · simpa using ha0
    · simpa using ha1
    · simp at hi
  have hV : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b), p.2 ∈ wordCylinder [1] := by
    refine ((isOpen_wordCylinder [1]).preimage continuous_snd).mem_nhds ?_
    change b ∈ wordCylinder [1]
    rw [mem_wordCylinder_iff]
    rintro (_ | i) hi
    · simpa using hb0
    · simp at hi
  filter_upwards [hU, hV] with p hp1 hp2
  rw [mem_wordCylinder_iff] at hp1 hp2
  exact holeShift_eq_zeroSeq_of_zero_zero (hp1 0 (by simp)) (hp1 1 (by simp)) (hp2 0 (by simp))

/-- If $\mathbf{a}$ starts with $0$ and $\mathbf{b}$ starts with $11$, then
$\Omega_{\mathbf{a}', \mathbf{b}'} = \Omega_{\mathbf{a}', 1^\infty}$ for all
$(\mathbf{a}', \mathbf{b}')$ in a neighborhood of $(\mathbf{a}, \mathbf{b})$. -/
theorem eventually_holeShift_eq_oneSeq {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    (hb1 : b 1 = 1) :
    ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      holeShift p.1 p.2 = holeShift p.1 oneSeq := by
  let swapFlip : (ℕ → Fin 2) × (ℕ → Fin 2) → (ℕ → Fin 2) × (ℕ → Fin 2) :=
    fun p ↦ (flipSeq p.2, flipSeq p.1)
  have hcont : Continuous swapFlip :=
    (continuous_flipSeq.comp continuous_snd).prodMk (continuous_flipSeq.comp continuous_fst)
  filter_upwards [hcont.continuousAt (x := (a, b)).eventually
    (eventually_holeShift_eq_zeroSeq (by simp [hb0]) (by simp [hb1]) (by simp [ha0]))] with p hp
  ext x
  dsimp [swapFlip] at hp
  rw [← mem_holeShift_flipSeq_iff, hp, ← flipSeq_oneSeq, mem_holeShift_flipSeq_iff]

/-- Periodic endpoint reduction $\Omega_{0110^\infty, 1001^\infty} =
\Omega_{(01)^\infty, (10)^\infty}$. -/
theorem holeShift_prependWord_011_100_eq_periodicWord_01_10 :
    holeShift (prependWord [0, 1, 1] zeroSeq) (prependWord [1, 0, 0] oneSeq) =
      holeShift (periodicWord [0, 1]) (periodicWord [1, 0]) := by
  let A := prependWord [0, 1, 1] zeroSeq
  let B := prependWord [1, 0, 0] oneSeq
  have hshA : shift 2 A = prependWord [1] zeroSeq := by
    simpa [A] using shift_prependWord_of_lt (w := [0, 1, 1]) (k := 2) (by simp) zeroSeq
  have hA_lt : toLex A < toLex (shift 2 A) := by
    rw [hshA]
    exact toLex_lt_of_zero_one (by simp [A, prependWord_apply_of_lt])
      (by simp [prependWord_apply_of_lt])
  have hshA_lt_B : toLex (shift 2 A) < toLex B := by
    rw [hshA]
    refine toLex_lt_of_prefix_eq (k := 3) (fun j hj ↦ ?_) ?_
    · rcases j with _ | _ | _ | j
      · simp [B, prependWord_apply_of_lt]
      · dsimp [B]; rw [prependWord_apply_of_le (by simp), zeroSeq_apply,
          prependWord_apply_of_lt (by simp)]; rfl
      · dsimp [B]; rw [prependWord_apply_of_le (by simp), zeroSeq_apply,
          prependWord_apply_of_lt (by simp)]; rfl
      · omega
    · dsimp [B]; rw [prependWord_apply_of_le (by simp), zeroSeq_apply,
        prependWord_apply_of_le (by simp), oneSeq_apply]; decide
  have hprefA : prefixList A 2 = [0, 1] :=
    List.ext_getElem (by simp) fun i hi1 _ ↦ by
      rw [getElem_prefixList]
      rcases i with _ | _ | i
      · simp [A, prependWord_apply_of_lt]
      · dsimp [A]; rw [prependWord_apply_of_lt (by simp)]; rfl
      · simp at hi1
  have heq1 : holeShift A B = holeShift (periodicWord [0, 1]) B := by
    rw [holeShift_eq_periodicWord_left (by omega : 1 ≤ 2) hA_lt hshA_lt_B, hprefA]
  have hshB : shift 2 B = prependWord [0] oneSeq := by
    simpa [B] using shift_prependWord_of_lt (w := [1, 0, 0]) (k := 2) (by simp) oneSeq
  have hp_lt_shB : toLex (periodicWord [0, 1]) < toLex (shift 2 B) := by
    rw [hshB]
    refine toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ ?_) ?_
    · rcases j with _ | _ | j
      · rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_le (by simp), oneSeq_apply]
        rfl
      · omega
    · rw [periodicWord_apply_of_ne_nil (by simp), prependWord_apply_of_le (by simp), oneSeq_apply]
      decide
  have hshB_lt_B : toLex (shift 2 B) < toLex B := by
    rw [hshB]
    exact toLex_lt_of_zero_one (by simp [prependWord_apply_of_lt])
      (by simp [B, prependWord_apply_of_lt])
  have hprefB : prefixList B 2 = [1, 0] :=
    List.ext_getElem (by simp) fun i hi1 _ ↦ by
      rw [getElem_prefixList]
      rcases i with _ | _ | i
      · simp [B, prependWord_apply_of_lt]
      · dsimp [B]; rw [prependWord_apply_of_lt (by simp)]; rfl
      · simp at hi1
  exact heq1.trans (by
    rw [holeShift_eq_periodicWord_right (by omega : 1 ≤ 2) hp_lt_shB hshB_lt_B, hprefB])

/-- The alternating-endpoint hole subshift $\Omega_{(01)^\infty, (10)^\infty}$ is countable. -/
theorem countable_holeShift_periodicWord_01_10 :
    (holeShift (periodicWord [0, 1]) (periodicWord [1, 0])).Countable := by
  let a := periodicWord [0, 1]
  let b := periodicWord [1, 0]
  have ha0 : a 0 = 0 := periodicWord_apply_of_lt (by simp : 0 < ([0, 1] : List (Fin 2)).length)
  have hb0 : b 0 = 1 := periodicWord_apply_of_lt (by simp : 0 < ([1, 0] : List (Fin 2)).length)
  have halt : ∀ z ∈ holeShift a b, z 0 ≠ z 1 → z = a ∨ z = b := by
    intro z hz hz01
    have hz' := (mem_holeShift_iff_of_zero_one ha0 hb0).mp hz
    have hstep : ∀ m : ℕ, (z m = 0 ∧ z (m + 1) = 1) ∨ (z m = 1 ∧ z (m + 1) = 0) := by
      intro m
      induction m with
      | zero =>
        rcases fin2_eq_zero_or_one (z 0) with h0 | h1 <;>
          rcases fin2_eq_zero_or_one (z 1) with h0' | h1'
        · exact absurd (h0.trans h0'.symm) hz01
        · exact .inl ⟨h0, h1'⟩
        · exact .inr ⟨h1, h0'⟩
        · exact absurd (h1.trans h1'.symm) hz01
      | succ m ih =>
        rcases ih with ⟨hm0, hm1⟩ | ⟨hm1, hm0⟩
        · refine .inr ⟨hm1, ?_⟩
          have hpre : ∀ j < 2, shift m z j = a j := fun j hj ↦ by
            rcases j with _ | _ | j
            · simpa [a, ha0] using hm0
            · rw [shift_apply, show a 1 = 1 from
                periodicWord_apply_of_lt (by simp : 1 < ([0, 1] : List (Fin 2)).length)]
              exact hm1
            · omega
          have h2 : shift m z 2 ≤ a 2 := Pi.apply_le_of_toLex (hz'.1 m hm0) hpre
          rw [show a 2 = 0 by simp [a, periodicWord_apply_of_ne_nil], shift_apply,
            show m + 2 = m + 1 + 1 by omega] at h2
          exact le_antisymm h2 (fin2_zero_le _)
        · refine .inl ⟨hm0, ?_⟩
          have hpre : ∀ j < 2, b j = shift m z j := fun j hj ↦ by
            rcases j with _ | _ | j
            · simpa [b, hb0] using hm1.symm
            · rw [shift_apply, show b 1 = 0 from
                periodicWord_apply_of_lt (by simp : 1 < ([1, 0] : List (Fin 2)).length)]
              exact hm0.symm
            · omega
          have h2 : b 2 ≤ shift m z 2 := Pi.apply_le_of_toLex (hz'.2 m hm1) hpre
          rw [show b 2 = 1 by simp [b, periodicWord_apply_of_ne_nil], shift_apply,
            show m + 2 = m + 1 + 1 by omega] at h2
          exact le_antisymm (fin2_le_one _) h2
    have hper : ∀ y : ℕ → Fin 2, (∀ n, y (n + 2) = y n) → z 0 = y 0 → z 1 = y 1 → z = y := by
      intro y hy h0 h1
      refine funext fun n ↦ ?_
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        rcases n with _ | _ | n
        · exact h0
        · exact h1
        · have hzn2 : z (n + 2) = z n := by
            rcases hstep n with ⟨hn0, hn1⟩ | ⟨hn1, hn0⟩
            · exact ((hstep (n + 1)).resolve_left (by simp [hn1])).2.trans hn0.symm
            · exact ((hstep (n + 1)).resolve_right (by simp [hn0])).2.trans hn1.symm
          rw [hzn2, hy n]; exact ihn n (by omega)
    rcases hstep 0 with ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩
    · refine .inl (hper a (fun n ↦ ?_) (hz0.trans ha0.symm)
        (hz1.trans (periodicWord_apply_of_lt (by simp : 1 < ([0, 1] : List (Fin 2)).length)).symm))
      have hsh := congrFun (shift_length_periodicWord [0, 1]) n
      dsimp [a]
      rwa [shift_apply, List.length_cons, List.length_cons, List.length_nil, Nat.add_comm] at hsh
    · refine .inr (hper b (fun n ↦ ?_) (hz0.trans hb0.symm)
        (hz1.trans (periodicWord_apply_of_lt (by simp : 1 < ([1, 0] : List (Fin 2)).length)).symm))
      have hsh := congrFun (shift_length_periodicWord [1, 0]) n
      dsimp [b]
      rwa [shift_apply, List.length_cons, List.length_cons, List.length_nil, Nat.add_comm] at hsh
  have hsub : holeShift a b ⊆ {zeroSeq, oneSeq} ∪
      ⋃ w : List (Fin 2), {prependWord w a, prependWord w b} := by
    intro x hx
    by_cases hdiff : ∃ k : ℕ, x k ≠ x (k + 1)
    · rcases hdiff with ⟨k, hk⟩
      refine .inr (mem_iUnion.mpr ⟨prefixList x k, ?_⟩)
      rcases halt (shift k x) (mapsTo_shift_holeShift a b k hx)
          (by simpa [shift_apply] using hk) with hsha | hshb
      · exact .inl (by simpa [hsha] using (prependWord_prefixList_shift x k).symm)
      · exact .inr (mem_singleton_iff.mpr
          (by simpa [hshb] using (prependWord_prefixList_shift x k).symm))
    · push Not at hdiff
      have hconst : ∀ n : ℕ, x n = x 0 := fun n ↦
        Nat.rec rfl (fun m ih ↦ (hdiff m).symm.trans ih) n
      rcases fin2_eq_zero_or_one (x 0) with hx0 | hx1
      · exact .inl (.inl (funext fun n ↦ (hconst n).trans hx0))
      · exact .inl (.inr (mem_singleton_iff.mpr (funext fun n ↦ (hconst n).trans hx1)))
  exact (((countable_singleton _).insert _).union
    (countable_iUnion fun _ ↦ (countable_singleton _).insert _)).mono hsub

/-- The hole subshift $\Omega_{0110^\infty, 1001^\infty}$ is countable. -/
theorem countable_holeShift_prependWord_011_100 :
    (holeShift (prependWord [0, 1, 1] zeroSeq) (prependWord [1, 0, 0] oneSeq)).Countable := by
  rw [holeShift_prependWord_011_100_eq_periodicWord_01_10]
  exact countable_holeShift_periodicWord_01_10

end Papers.arxiv_2509_04227
