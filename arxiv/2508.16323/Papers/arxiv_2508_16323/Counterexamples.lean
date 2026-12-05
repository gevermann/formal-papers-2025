module

public import Papers.arxiv_2508_16323.EndemicAndExamples
public import Papers.arxiv_2508_16323.SmallRankTorus
public import Papers.arxiv_2508_16323.TwoAndThreeCurves

import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Formalization Notes Counterexamples and Key-Result Disproofs

Provides compiling, standard-Lean-axiom witnesses on genuine canonical carriers for:
1. **Refutations of Key Results (`kesisen.tex:195-205, 884-904`)**:
   - `theorem_torus_sufficiency_false` and `theorem_torus_necessity_false`: refutations of both
     directions of `Theorem torus` for every `N ≥ 5`, together with
     `standing_hypotheses_nonvacuous`.
   - `cor_perm_invariance_false`, `cor_restrictive_toz_zero_div`, and
     `cor_restrictive_toz_fails_theorem`: refutations of both parts of `Corollary`
     (`kesisen.tex:895-904`).
2. **Repairable Source Discrepancy Counterexamples**:
   - `Lemma alldiv` (`kesisen.tex:669-673`): omitted `(u; ν_l, ν_l; ν_l, ν_l, v)` case and `u = v`
     equality (`alldiv_omitted_case_counterexample`, `alldiv_strict_ineq_counterexample`).
   - Literal `nuJ` index bound `1 ≤ i < min(3, j)` (`kesisen.tex:323, 667`):
     `literal_nuJ_counterexample`.
   - `Proposition n1cozum` (`kesisen.tex:408-412`): `m = 1` and `m = -3` omissions
     (`n1cozum_one_counterexample`, `n1cozum_neg_counterexample`).
   - `(a; b, 0)` criteria (`kesisen.tex:290, 580`): `scheme3 1 (-1) 0` and `scheme3 1 0 0`
     (`ab0_gt_counterexample`, `ab0_ne_counterexample`).
   - `Proposition herdurum`(i) (`kesisen.tex:531`): `scheme3 1 1 1`
     (`herdurum_circledast2_counterexample`).
   - Coprime-shift `Lemma L603` (`kesisen.tex:603-608`): `c = 0` failure and non-uniqueness mod
     `∏_{p ∣ c(a-b)} p` (`l603_c_zero_counterexample`, `l603_nonunique_counterexample`).
   - Section 3.2 parity split (`kesisen.tex:920-921`): all-nonzero `E' = 2, E'' = 4` pair
     satisfying `HasCircledast2` (`sec32_parity_circledast2_counterexample`).
   - Section 3.3 numeric/Plücker errata (`kesisen.tex:1042, 1100, 1129-1158`):
     `sec33_ex4_ex6_ex7_ex8_errata`.
-/

public section

namespace Papers.arxiv_2508_16323

/-! ### 1. Shared Helpers -/

private lemma pvInt_eq {p k : ℕ} (hp : 1 < p) {a : ℤ} (ha : a ≠ 0)
    (hdvd : (p : ℤ) ^ k ∣ a) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ a) :
    padicValInt p a = k := by
  have hne : p ≠ 1 := by omega
  have h1 : k ≤ padicValInt p a :=
    Or.resolve_left ((padicValInt_dvd_iff_of_ne_one hne k a).mp hdvd) ha
  have h2 : ¬ k + 1 ≤ padicValInt p a := fun h ↦
    hndvd ((padicValInt_dvd_iff_of_ne_one hne (k + 1) a).mpr (Or.inr h))
  omega

private lemma pvNat_eq {p k n : ℕ} (hp : 1 < p) (hn : n ≠ 0)
    (hdvd : p ^ k ∣ n) (hndvd : ¬ p ^ (k + 1) ∣ n) : padicValNat p n = k := by
  have h := pvInt_eq hp (Int.natCast_ne_zero.mpr hn)
    (by exact_mod_cast hdvd) (by exact_mod_cast hndvd)
  rwa [padicValInt.of_nat, ← Nat.padicValNat_def] at h

private lemma g123_eq_fin {N : ℕ} (m : NScheme N) (h3 : 3 ≤ N)
    (i0 i1 i2 : Fin N) (h0 : i0.val = 0) (h1 : i1.val = 1) (h2 : i2.val = 2) :
    g123 m = Int.gcd (m i0 i1) (m i0 i2) := by
  rw [g123_eq_of_le m h3, show (⟨0, by omega⟩ : Fin N) = i0 from Fin.ext h0.symm,
    show (⟨1, by omega⟩ : Fin N) = i1 from Fin.ext h1.symm,
    show (⟨2, by omega⟩ : Fin N) = i2 from Fin.ext h2.symm]

private def schemeOfVecs {N : ℕ} (u : Fin N → Fin 2 → ℤ) : NScheme N :=
  NScheme.ofUpper fun i j _ ↦ u i 0 * u j 1 - u i 1 * u j 0

private lemma schemeOfVecs_apply {N : ℕ} (u : Fin N → Fin 2 → ℤ) (i j : Fin N) :
    schemeOfVecs u i j = u i 0 * u j 1 - u i 1 * u j 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact NScheme.ofUpper_apply_lt _ hij
  · rw [NScheme.diag]; ring
  · rw [NScheme.skew, schemeOfVecs, NScheme.ofUpper_apply_lt _ hji]; ring

private lemma smul_allNonzero {N : ℕ} {c : ℤ} (hc : c ≠ 0) {m : NScheme N}
    (hm : m.AllNonzero) : (c • m).AllNonzero := by
  rw [NScheme.allNonzero_def] at hm ⊢
  intro i j hij; rw [NScheme.zsmul_apply]; exact mul_ne_zero hc (hm hij)

private lemma smul_hasTriangle {N : ℕ} (c : ℤ) {m : NScheme N} (ht : HasTriangle m) :
    HasTriangle (c • m) := by
  rw [hasTriangle_def] at ht ⊢; intro i j k hij hjk
  obtain ⟨h1, h2⟩ := ht i j k hij hjk
  simp only [NScheme.zsmul_apply, Int.gcd_mul_left, h1, h2, and_self]

private lemma smul_hasSquare {N : ℕ} (c : ℤ) {m : NScheme N} (hs : HasSquare m) :
    HasSquare (c • m) := by
  rw [hasSquare_def] at hs ⊢; intro i j k l hij hjk hkl
  have hpq := hs i j k l hij hjk hkl; rw [pluckerQuad_def] at hpq ⊢
  simp only [NScheme.zsmul_apply]; linear_combination c ^ 2 * hpq

private lemma tozEntry_eq_zero_idx {N : ℕ} (m : NScheme N) (p : ℕ) {j : Fin N}
    (hj : j.val = 0) : tozEntry m p j = 0 := by simp [tozEntry_def, hj]

private lemma tozEntry_eq_one_idx {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m) {j : Fin N} (hj : j.val = 1) :
    tozEntry m p j = 1 := by simp [tozEntry_def, hc, hj]

private lemma tozEntry_eq_two_idx {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m)
    {j : Fin N} (i0 i1 i2 : Fin N) (hj : j.val = 2)
    (h0 : i0.val = 0) (h1 : i1.val = 1) (h2 : i2.val = 2) :
    tozEntry m p j =
      if 0 < padicValInt p (m i0 i2) ∧
          padicValInt p (m i0 i2) = padicValInt p (m i1 i2) ∧
          padicValInt p (m i0 i2) = padicValInt p (m i0 i1) then 1 else 0 := by
  have h3 : 3 ≤ N := hc.2.1
  have e0 : (⟨0, by omega⟩ : Fin N) = i0 := Fin.ext h0.symm
  have e1 : (⟨1, by omega⟩ : Fin N) = i1 := Fin.ext h1.symm
  have e2 : (⟨2, by omega⟩ : Fin N) = i2 := Fin.ext h2.symm
  simp only [tozEntry_def, hc, and_self, dite_true, hj, OfNat.ofNat_ne_zero, ite_false,
    Nat.reduceEqDiff, ite_true, e0, e1, e2]

private lemma tozEntry_eq_ge3_idx {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m)
    {j : Fin N} (i0 i1 i2 : Fin N) (hj : 3 ≤ j.val)
    (h0 : i0.val = 0) (h1 : i1.val = 1) (h2 : i2.val = 2) :
    tozEntry m p j =
      if 0 < padicValInt p (m i0 j) ∧
          padicValInt p (m i0 j) = padicValInt p (m i1 j) ∧
          padicValInt p (m i0 j) = padicValInt p (m i2 j) ∧
          padicValInt p (m i0 j) ≤ nuL p m then
        (p : ℚ) ^ ((padicValInt p (m i0 j) : ℤ) - (nuL p m : ℤ)) else 0 := by
  have h3 : 3 ≤ N := hc.2.1
  have hn0 : j.val ≠ 0 := by omega
  have hn1 : j.val ≠ 1 := by omega
  have hn2 : j.val ≠ 2 := by omega
  have e0 : (⟨0, by omega⟩ : Fin N) = i0 := Fin.ext h0.symm
  have e1 : (⟨1, by omega⟩ : Fin N) = i1 := Fin.ext h1.symm
  have e2 : (⟨2, by omega⟩ : Fin N) = i2 := Fin.ext h2.symm
  simp only [tozEntry_def, hc, and_self, dite_true, hn0, hn1, hn2, ite_false, e0, e1, e2]

/-! ### 2. Refutation of `Theorem torus` (`kesisen.tex:195-205, 884-891`) for `N ≥ 5` -/

private def sufVecs (N : ℕ) (i : Fin N) : Fin 2 → ℤ :=
  if i.val = 0 then ![1, 0]
  else if i.val = 1 then ![1, 4]
  else if i.val = 2 then ![1, 8]
  else if i.val = 3 then ![0, 1]
  else if i.val = 4 then ![1, 1]
  else ![1, 8 * ((i.val : ℤ) - 3)]

private lemma sufVecs_prim (N : ℕ) (i : Fin N) : IsPrimitiveVec (sufVecs N i) := by
  dsimp only [sufVecs]; split_ifs
  · exact isPrimitiveVec_of_eq_one 0 rfl
  · exact isPrimitiveVec_of_eq_one 0 rfl
  · exact isPrimitiveVec_of_eq_one 0 rfl
  · exact isPrimitiveVec_of_eq_one 1 rfl
  · exact isPrimitiveVec_of_eq_one 0 rfl
  · exact isPrimitiveVec_of_eq_one 0 rfl

private lemma sufVecs_det_ne_zero {N : ℕ} {i j : Fin N} (hij : i < j) :
    sufVecs N i 0 * sufVecs N j 1 - sufVecs N i 1 * sufVecs N j 0 ≠ 0 := by
  have hlt : i.val < j.val := hij
  dsimp only [sufVecs]
  split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega

private def sufScheme (N : ℕ) : NScheme N := (2 : ℤ) • schemeOfVecs (sufVecs N)

private lemma sufScheme_apply {N : ℕ} (a b : Fin N) :
    sufScheme N a b = 2 * (sufVecs N a 0 * sufVecs N b 1 - sufVecs N a 1 * sufVecs N b 0) := by
  change ((2 : ℤ) • schemeOfVecs (sufVecs N)) a b = _
  rw [NScheme.zsmul_apply, schemeOfVecs_apply]

private lemma sufScheme_props {N : ℕ} (hN : 5 ≤ N) :
    (sufScheme N).AllNonzero ∧ HasTriangle (sufScheme N) ∧
    HasSquare (sufScheme N) ∧ HasCircledast (sufScheme N) := by
  let m₀ := schemeOfVecs (sufVecs N)
  have hm₀_nz : m₀.AllNonzero := (m₀.allNonzero_def).mpr fun i j hij ↦ by
    rw [schemeOfVecs_apply]; exact sufVecs_det_ne_zero hij
  have hm₀_real : RealizableOnTorus m₀ := realizableOnTorus_of_vectors m₀ (sufVecs N)
    (fun i ↦ Or.inr (sufVecs_prim N i)) fun i j hij ↦ (schemeOfVecs_apply _ i j).symm
  have hnz : (sufScheme N).AllNonzero := smul_allNonzero (by decide) hm₀_nz
  have htri : HasTriangle (sufScheme N) := smul_hasTriangle 2 (hm₀_real.hasTriangle hm₀_nz)
  have hsq : HasSquare (sufScheme N) := smul_hasSquare 2 hm₀_real.hasSquare
  let m := sufScheme N
  have hent : ∀ a b : Fin N, m a b = 2 * (sufVecs N a 0 * sufVecs N b 1 -
      sufVecs N a 1 * sufVecs N b 0) := fun a b ↦ sufScheme_apply a b
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩; let i3 : Fin N := ⟨3, by omega⟩
  let i4 : Fin N := ⟨4, by omega⟩
  have hm01 : m i0 i1 = 8 := by simp [hent, sufVecs, i0, i1]
  have hm02 : m i0 i2 = 16 := by simp [hent, sufVecs, i0, i2]
  have hm12 : m i1 i2 = 8 := by simp [hent, sufVecs, i1, i2]
  have hm03 : m i0 i3 = 2 := by simp [hent, sufVecs, i0, i3]
  have hm13 : m i1 i3 = 2 := by simp [hent, sufVecs, i1, i3]
  have hm23 : m i2 i3 = 2 := by simp [hent, sufVecs, i2, i3]
  have hm04 : m i0 i4 = 2 := by simp [hent, sufVecs, i0, i4]
  have hm14 : m i1 i4 = -6 := by simp [hent, sufVecs, i1, i4]
  have hm24 : m i2 i4 = -14 := by simp [hent, sufVecs, i2, i4]
  have hg : g123 m = 8 := by
    rw [g123_eq_fin m (by omega) i0 i1 i2 rfl rfl rfl, hm01, hm02]; decide
  have hnu : nuL 2 m = 3 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have hcond : Nat.Prime 2 ∧ 3 ≤ N ∧ 1 < g123 m ∧ 2 ∣ g123 m :=
    ⟨Nat.prime_two, by omega, by rw [hg]; decide, by rw [hg]; decide⟩
  have htoz2 : toz m 2 = 3 / 2 := by
    let S : Finset (Fin N) := {i0, i1, i2, i3, i4}
    have hzero : ∀ j ∈ Finset.univ, j ∉ S → tozEntry m 2 j = 0 := fun j _ hjS ↦ by
      have hj5 : 5 ≤ j.val := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2, i3, i4]
          at hjS; omega
      rw [tozEntry_eq_ge3_idx m hcond i0 i1 i2 (by omega) rfl rfl rfl, hnu]
      have h0j : m i0 j = 16 * ((j.val : ℤ) - 3) := by
        rw [hent]; simp only [sufVecs, i0, show ¬ (j.val = 0) by omega,
          show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega,
          show ¬ (j.val = 3) by omega, show ¬ (j.val = 4) by omega, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hd4 : (2 : ℤ) ^ 4 ∣ m i0 j := ⟨(j.val : ℤ) - 3, by rw [h0j]; ring⟩
      have hge4 : 4 ≤ padicValInt 2 (m i0 j) :=
        ((padicValInt_dvd_iff_of_ne_one Nat.prime_two.ne_one 4 _).mp hd4).resolve_left
          (m.allNonzero_ne hnz (Fin.ne_of_val_ne (by dsimp [i0]; omega)))
      rw [ite_eq_right (by omega)]
    rw [toz_def, ← Finset.sum_subset (Finset.subset_univ S) hzero]
    have h01234 : i0 ∉ ({i1, i2, i3, i4} : Finset (Fin N)) ∧
        i1 ∉ ({i2, i3, i4} : Finset (Fin N)) ∧ i2 ∉ ({i3, i4} : Finset (Fin N)) ∧
        i3 ∉ ({i4} : Finset (Fin N)) := by
      simp [Fin.ext_iff, i0, i1, i2, i3, i4]
    rw [Finset.sum_insert h01234.1, Finset.sum_insert h01234.2.1,
      Finset.sum_insert h01234.2.2.1, Finset.sum_insert h01234.2.2.2, Finset.sum_singleton]
    have e0 : tozEntry m 2 i0 = 0 := tozEntry_eq_zero_idx m 2 rfl
    have e1 : tozEntry m 2 i1 = 1 := tozEntry_eq_one_idx m hcond rfl
    have e2 : tozEntry m 2 i2 = 0 := by
      rw [tozEntry_eq_two_idx m hcond i0 i1 i2 rfl rfl rfl rfl, hm01, hm02,
        pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 3 ∣ 8 by decide) (by decide),
        pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 4 ∣ 16 by decide) (by decide)]
      norm_num
    have pv2 : padicValInt 2 (2 : ℤ) = 1 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
    have pvn6 : padicValInt 2 (-6 : ℤ) = 1 :=
      pvInt_eq (by decide) (by decide) (by decide) (by decide)
    have pvn14 : padicValInt 2 (-14 : ℤ) = 1 :=
      pvInt_eq (by decide) (by decide) (by decide) (by decide)
    have e3 : tozEntry m 2 i3 = 1 / 4 := by
      rw [tozEntry_eq_ge3_idx m hcond i0 i1 i2 (by simp [i3]) rfl rfl rfl, hnu,
        hm03, hm13, hm23, pv2]
      norm_num
    have e4 : tozEntry m 2 i4 = 1 / 4 := by
      rw [tozEntry_eq_ge3_idx m hcond i0 i1 i2 (by simp [i4]) rfl rfl rfl, hnu,
        hm04, hm14, hm24, pv2, pvn6, pvn14]
      norm_num
    rw [e0, e1, e2, e3, e4]; norm_num
  refine ⟨hnz, htri, hsq, (hasCircledast_def m).mpr fun p hp _ ↦ ?_⟩
  by_cases hp2 : p = 2
  · subst hp2; rw [htoz2]; norm_num
  · rw [toz_eq_zero_of_not m fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((hp.dvd_of_dvd_pow (by simpa [hg] using h.2.2.2 : p ∣ 2 ^ 3))))]
    exact_mod_cast hp.pos

private lemma sufScheme_not_realizable {N : ℕ} (hN : 5 ≤ N) :
    ¬ RealizableOnTorus (sufScheme N) := by
  intro hm
  obtain ⟨v, hv, hdet⟩ := exists_primitive_vectors_of_realizableOnTorus (by omega) hm
    (sufScheme_props hN).1
  let i0 : Fin N := ⟨0, by omega⟩; let i3 : Fin N := ⟨3, by omega⟩; let i4 : Fin N := ⟨4, by omega⟩
  have hreal3 : RealizableOnTorus (NScheme.scheme3 2 2 (-2)) := by
    refine realizableOnTorus_of_vectors (NScheme.scheme3 2 2 (-2)) ![v i0, v i3, v i4]
      (fun a ↦ Or.inr (by fin_cases a <;> exact hv _)) (fun a b hab ↦ ?_)
    have hent : ∀ x y : Fin N, sufScheme N x y =
        2 * (sufVecs N x 0 * sufVecs N y 1 - sufVecs N x 1 * sufVecs N y 0) :=
      fun x y ↦ sufScheme_apply x y
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    · simpa [hent, sufVecs, i0, i3] using hdet i0 i3 (by simp [Fin.lt_def, i0, i3])
    · simpa [hent, sufVecs, i0, i4] using hdet i0 i4 (by simp [Fin.lt_def, i0, i4])
    · simpa [hent, sufVecs, i3, i4] using hdet i3 i4 (by simp [Fin.lt_def, i3, i4])
  have hnz3 : (NScheme.scheme3 2 2 (-2)).AllNonzero :=
    (NScheme.allNonzero_def _).mpr fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hc2 := ((realizableOnTorus_three_iff_circledast2 hnz3).mp hreal3).2 (by
    rw [g123_eq_fin _ le_rfl 0 1 2 rfl rfl rfl]; simp)
  rw [hasCircledast2_def] at hc2
  have hfail := hc2 0 1 2 (by decide) (by decide)
  rw [hasTripleCircledast2_def] at hfail
  simp [padicValInt_neg_eq] at hfail

/-- **Refutation of `Theorem torus` (`kesisen.tex:195-205, 884-891`) — Sufficiency fails for all
`N ≥ 5`**: `sufScheme N` satisfies `AllNonzero`, `HasTriangle`, `HasSquare`, and `HasCircledast`
(`toz m 2 = 3/2 < 2`, `toz m p = 0` for odd primes `p`), yet is not realizable on a torus. -/
theorem theorem_torus_sufficiency_false {N : ℕ} (hN : 5 ≤ N) :
    ∃ m : NScheme N,
      m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ HasCircledast m ∧ ¬ RealizableOnTorus m :=
  ⟨sufScheme N, (sufScheme_props hN).1, (sufScheme_props hN).2.1, (sufScheme_props hN).2.2.1,
    (sufScheme_props hN).2.2.2, sufScheme_not_realizable hN⟩

private def necVecs (N : ℕ) (i : Fin N) : Fin 2 → ℤ :=
  if i.val = 0 then ![1, 0]
  else if i.val = 1 then ![1, 4]
  else if i.val = 2 then ![3, 4]
  else ![2 * (i.val : ℤ) - 5, 2]

private lemma necVecs_prim (N : ℕ) (i : Fin N) : IsPrimitiveVec (necVecs N i) := by
  dsimp only [necVecs]; split_ifs
  · exact isPrimitiveVec_of_eq_one 0 rfl
  · exact isPrimitiveVec_of_eq_one 0 rfl
  · rw [isPrimitiveVec_fin2_iff_gcd]; decide
  · rw [isPrimitiveVec_fin2_iff_gcd]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hg : Int.gcd (2 * (i.val : ℤ) - 5) 2 =
        Int.gcd (2 * (i.val : ℤ) - 5 - 2 * (-3 + (i.val : ℤ))) 2 :=
      (Int.gcd_sub_mul_left_left 2 (2 * (i.val : ℤ) - 5) (-3 + (i.val : ℤ))).symm
    have heq : 2 * (i.val : ℤ) - 5 - 2 * (-3 + (i.val : ℤ)) = 1 := by ring
    rw [hg, heq]; decide

private lemma necVecs_det_ne_zero {N : ℕ} {i j : Fin N} (hij : i < j) :
    necVecs N i 0 * necVecs N j 1 - necVecs N i 1 * necVecs N j 0 ≠ 0 := by
  have hlt : i.val < j.val := hij
  dsimp only [necVecs]
  split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega

private lemma pv2_two_mul_odd {z : ℤ} (hodd : ¬ (2 : ℤ) ∣ z) :
    padicValInt 2 (2 * z) = 1 := by
  have hz : z ≠ 0 := fun h0 ↦ hodd (h0 ▸ dvd_zero _)
  exact pvInt_eq (by decide) (mul_ne_zero (by decide) hz) ⟨z, rfl⟩ fun ⟨q, hq⟩ ↦
    hodd ⟨q, by omega⟩

private def necScheme (N : ℕ) : NScheme N := schemeOfVecs (necVecs N)

private lemma necScheme_apply {N : ℕ} (a b : Fin N) :
    necScheme N a b = necVecs N a 0 * necVecs N b 1 - necVecs N a 1 * necVecs N b 0 := by
  change schemeOfVecs (necVecs N) a b = _
  rw [schemeOfVecs_apply]

private lemma necScheme_props {N : ℕ} (hN : 5 ≤ N) :
    (necScheme N).AllNonzero ∧ RealizableOnTorus (necScheme N) ∧ ¬ HasCircledast (necScheme N) := by
  let m := necScheme N
  have hnz : m.AllNonzero := (m.allNonzero_def).mpr fun i j hij ↦ by
    dsimp only [m]; rw [necScheme_apply]; exact necVecs_det_ne_zero hij
  have hreal : RealizableOnTorus m := realizableOnTorus_of_vectors m (necVecs N)
    (fun i ↦ Or.inr (necVecs_prim N i)) fun i j hij ↦ (schemeOfVecs_apply _ i j).symm
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩; let i2 : Fin N := ⟨2, by omega⟩
  have hm01 : m i0 i1 = 4 := by simp [m, necScheme_apply, necVecs, i0, i1]
  have hm02 : m i0 i2 = 4 := by simp [m, necScheme_apply, necVecs, i0, i2]
  have hm12 : m i1 i2 = -8 := by simp [m, necScheme_apply, necVecs, i1, i2]
  have hg : g123 m = 4 := by
    rw [g123_eq_fin m (by omega) i0 i1 i2 rfl rfl rfl, hm01, hm02]; decide
  have hnu : nuL 2 m = 2 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have hcond : Nat.Prime 2 ∧ 3 ≤ N ∧ 1 < g123 m ∧ 2 ∣ g123 m :=
    ⟨Nat.prime_two, by omega, by rw [hg]; decide, by rw [hg]; decide⟩
  let S : Finset (Fin N) := {i0, i1, i2}
  have hcompl_card : (Finset.univ \ S).card = N - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have h12 : i0 ∉ ({i1, i2} : Finset (Fin N)) ∧ i1 ∉ ({i2} : Finset (Fin N)) := by
      simp [Fin.ext_iff, i0, i1, i2]
    rw [Finset.card_insert_of_notMem h12.1, Finset.card_insert_of_notMem h12.2,
      Finset.card_singleton]
  have he_ge3 : ∀ j ∈ Finset.univ \ S, tozEntry m 2 j = 1 / 2 := fun j hj ↦ by
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hj3 : 3 ≤ j.val := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2] at hjS; omega
    have h0j : m i0 j = 2 := by
      dsimp only [m]; rw [necScheme_apply]; simp [necVecs, i0, show ¬ (j.val = 0) by omega,
        show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega]
    have h1j : m i1 j = 2 * (11 - 4 * (j.val : ℤ)) := by
      dsimp only [m]; rw [necScheme_apply]; simp only [necVecs, i1, show ¬ (j.val = 0) by omega,
        show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
    have h2j : m i2 j = 2 * (13 - 4 * (j.val : ℤ)) := by
      dsimp only [m]; rw [necScheme_apply]; simp only [necVecs, i2, show ¬ (j.val = 0) by omega,
        show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
    rw [tozEntry_eq_ge3_idx m hcond i0 i1 i2 hj3 rfl rfl rfl, hnu, h0j, h1j, h2j,
      pv2_two_mul_odd (by omega : ¬ (2 : ℤ) ∣ 11 - 4 * (j.val : ℤ)),
      pv2_two_mul_odd (by omega : ¬ (2 : ℤ) ∣ 13 - 4 * (j.val : ℤ)),
      pvInt_eq (by decide) (by decide) (by decide : (2 : ℤ) ^ 1 ∣ 2) (by decide)]
    norm_num
  have hsum_split :
      toz m 2 = (∑ j ∈ S, tozEntry m 2 j) + ∑ j ∈ Finset.univ \ S, tozEntry m 2 j := by
    rw [toz_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hsumS : ∑ j ∈ S, tozEntry m 2 j = 1 := by
    have h12 : i0 ∉ ({i1, i2} : Finset (Fin N)) ∧ i1 ∉ ({i2} : Finset (Fin N)) := by
      simp [Fin.ext_iff, i0, i1, i2]
    rw [Finset.sum_insert h12.1, Finset.sum_insert h12.2, Finset.sum_singleton,
      tozEntry_eq_zero_idx m 2 rfl, tozEntry_eq_one_idx m hcond rfl,
      tozEntry_eq_two_idx m hcond i0 i1 i2 rfl rfl rfl rfl, hm02, hm12,
      pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 2 ∣ 4 by decide) (by decide),
      pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 3 ∣ -8 by decide) (by decide)]
    norm_num
  have htoz2 : toz m 2 = 1 + ((N : ℚ) - 3) / 2 := by
    rw [hsum_split, hsumS, Finset.sum_congr rfl he_ge3, Finset.sum_const, hcompl_card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 3 ≤ N)]
    push_cast; ring
  refine ⟨hnz, hreal, fun hcir ↦ ?_⟩
  have hlt := (hasCircledast_def m).mp hcir 2 Nat.prime_two (by omega)
  rw [htoz2] at hlt
  have hN5 : (5 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  linarith

/-- **Refutation of `Theorem torus` (`kesisen.tex:195-205, 884-891`) — Necessity fails for all
`N ≥ 5`**: `necScheme N` satisfies `AllNonzero` and `RealizableOnTorus`, yet has
`toz m 2 = 1 + (N - 3) / 2 ≥ 2`, failing `HasCircledast`. -/
theorem theorem_torus_necessity_false {N : ℕ} (hN : 5 ≤ N) :
    ∃ m : NScheme N, m.AllNonzero ∧ RealizableOnTorus m ∧ ¬ HasCircledast m :=
  ⟨necScheme N, necScheme_props hN⟩

/-- Non-vacuity witness for all standing hypotheses (`AllNonzero`, `HasTriangle`, `HasSquare`,
`HasCircledast`, `RealizableOnTorus`) for every `N ≥ 2`. -/
theorem standing_hypotheses_nonvacuous {N : ℕ} (_hN : 2 ≤ N) :
    ∃ m : NScheme N, m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ HasCircledast m ∧
      RealizableOnTorus m := by
  let u : Fin N → Fin 2 → ℤ := fun i ↦ ![1, (i.val : ℤ)]
  let m := schemeOfVecs u
  have hreal : RealizableOnTorus m := realizableOnTorus_of_vectors m u
    (fun i ↦ Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) fun i j hij ↦ (schemeOfVecs_apply _ i j).symm
  have hnz : m.AllNonzero := (m.allNonzero_def).mpr fun i j hij ↦ by
    rw [schemeOfVecs_apply]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlt : i.val < j.val := hij; omega
  refine ⟨m, hnz, hreal.hasTriangle hnz, hreal.hasSquare, (hasCircledast_def m).mpr fun p hp _ ↦ ?_,
    hreal⟩
  rw [toz_eq_zero_of_not m ?_]
  · exact_mod_cast hp.pos
  · rintro ⟨_, hN3, hgt, _⟩
    rw [g123_eq_of_le m hN3, schemeOfVecs_apply] at hgt
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      Nat.cast_one, mul_one, sub_zero, Int.gcd_one_left] at hgt
    omega

/-! ### 3. Refutation of `Corollary` (`kesisen.tex:895-904`) Parts (1) and (2) -/

/-- **Refutation of `Corollary` Part (1) (`kesisen.tex:896`)**: under `AllNonzero`, `HasTriangle`,
and `HasSquare`, `HasCircledast` fails permutation invariance for every `N ≥ 5`. -/
theorem cor_perm_invariance_false {N : ℕ} (hN : 5 ≤ N) :
    ∃ (m : NScheme N) (σ : Equiv.Perm (Fin N)),
      m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ ¬ HasCircledast m ∧
      HasCircledast (m.perm σ) := by
  obtain ⟨hnz, hreal, hncir⟩ := necScheme_props hN
  let m := necScheme N
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩; let i3 : Fin N := ⟨3, by omega⟩
  let σ : Equiv.Perm (Fin N) := Equiv.swap i1 i3
  let m' := m.perm σ
  have hσ0 : σ i0 = i0 := Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [i0, i1]))
    (Fin.ne_of_val_ne (by simp [i0, i3]))
  have hσ1 : σ i1 = i3 := Equiv.swap_apply_left i1 i3
  have hσ2 : σ i2 = i2 := Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [i2, i1]))
    (Fin.ne_of_val_ne (by simp [i2, i3]))
  have hσ3 : σ i3 = i1 := Equiv.swap_apply_right i1 i3
  have hσ_ge4 : ∀ j : Fin N, 4 ≤ j.val → σ j = j := fun j hj ↦
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [i1]; omega))
      (Fin.ne_of_val_ne (by dsimp [i3]; omega))
  have hent : ∀ a b : Fin N, m' a b =
      necVecs N (σ a) 0 * necVecs N (σ b) 1 - necVecs N (σ a) 1 * necVecs N (σ b) 0 :=
    fun a b ↦ by dsimp only [m', m]; rw [NScheme.perm_apply, necScheme_apply]
  have hm'01 : m' i0 i1 = 2 := by simp [hent, hσ0, hσ1, necVecs, i0, i3]
  have hm'02 : m' i0 i2 = 4 := by simp [hent, hσ0, hσ2, necVecs, i0, i2]
  have hm'03 : m' i0 i3 = 4 := by simp [hent, hσ0, hσ3, necVecs, i0, i1]
  have hg : g123 m' = 2 := by
    rw [g123_eq_fin m' (by omega) i0 i1 i2 rfl rfl rfl, hm'01, hm'02]; decide
  have hnu : nuL 2 m' = 1 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have hcond : Nat.Prime 2 ∧ 3 ≤ N ∧ 1 < g123 m' ∧ 2 ∣ g123 m' :=
    ⟨Nat.prime_two, by omega, by omega, by rw [hg]⟩
  have hzero : ∀ j : Fin N, j ≠ i1 → tozEntry m' 2 j = 0 := fun j hj ↦ by
    rcases (by omega : j.val = 0 ∨ j.val = 2 ∨ j.val = 3 ∨ 4 ≤ j.val ∨ j.val = 1) with
      hj0 | hj2 | hj3 | hj4 | hj1
    · exact tozEntry_eq_zero_idx m' 2 hj0
    · rw [tozEntry_eq_two_idx m' hcond i0 i1 i2 hj2 rfl rfl rfl, hm'01, hm'02,
        pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 2 ∣ 4 by decide) (by decide),
        pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 1 ∣ 2 by decide) (by decide)]
      norm_num
    · rw [tozEntry_eq_ge3_idx m' hcond i0 i1 i2 (by omega) rfl rfl rfl, hnu]
      have hj3' : j = i3 := Fin.ext hj3
      rw [hj3', hm'03, pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 2 ∣ 4 by decide)
        (by decide)]
      norm_num
    · rw [tozEntry_eq_ge3_idx m' hcond i0 i1 i2 (by omega) rfl rfl rfl, hnu]
      have h0j : m' i0 j = 2 := by
        rw [hent, hσ0, hσ_ge4 j hj4]
        simp [necVecs, i0, show ¬ (j.val = 0) by omega, show ¬ (j.val = 1) by omega,
          show ¬ (j.val = 2) by omega]
      have h1j : m' i1 j = 4 * (3 - (j.val : ℤ)) := by
        rw [hent, hσ1, hσ_ge4 j hj4]
        simp only [necVecs, i3, show ¬ (j.val = 0) by omega,
          show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num; ring
      have hge2 : 2 ≤ padicValInt 2 (m' i1 j) :=
        ((padicValInt_dvd_iff_of_ne_one Nat.prime_two.ne_one 2 _).mp
          ⟨3 - (j.val : ℤ), by rw [h1j]; ring⟩).resolve_left (by rw [h1j]; omega)
      rw [h0j, pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 1 ∣ 2 by decide) (by decide),
        ite_eq_right (by omega)]
    · exact absurd (Fin.ext hj1) hj
  have htoz2 : toz m' 2 = 1 := by
    rw [toz_def, Finset.sum_eq_single i1 (fun j _ hj ↦ hzero j hj)
      (fun h ↦ absurd (Finset.mem_univ i1) h), tozEntry_eq_one_idx m' hcond rfl]
  refine ⟨m, σ, hnz, hreal.hasTriangle hnz, hreal.hasSquare, hncir,
    (hasCircledast_def m').mpr fun p hp _ ↦ ?_⟩
  by_cases hp2 : p = 2
  · subst hp2; rw [htoz2]; norm_num
  · rw [toz_eq_zero_of_not m' fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((hp.dvd_of_dvd_pow (by simpa [hg] using h.2.2.2 : p ∣ 2 ^ 1))))]
    exact_mod_cast hp.pos

/-- Literal restrictive column contribution `(ν_{lj} - ν_l + 1)⁻¹` from `Corollary` Part (2)
(`kesisen.tex:899-903`). -/
noncomputable def restrictiveTozEntry {N : ℕ} (m : NScheme N) (p : ℕ) (j : Fin N) : ℚ :=
  if _ : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m then
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else if j.val = 2 then
      let v01 := padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩)
      let v02 := padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩)
      let v12 := padicValInt p (m ⟨1, by omega⟩ ⟨2, by omega⟩)
      if 0 < v02 ∧ v02 = v12 ∧ v02 = v01 then 1 else 0
    else
      if (∀ i : Fin N, i < j → padicValInt p (m i j) = nuJ p m j) ∧ nuJ p m j ≤ nuL p m then
        ((nuJ p m j : ℚ) - (nuL p m : ℚ) + 1)⁻¹
      else 0
  else 0

/-- Literal restrictive `\toz` sum from `Corollary` Part (2) (`kesisen.tex:899-903`). -/
noncomputable def restrictiveToz {N : ℕ} (m : NScheme N) (p : ℕ) : ℚ :=
  ∑ j : Fin N, restrictiveTozEntry m p j

/-- Base-`p` exponential variant `p^{ν_{lj} - ν_l}` of the restrictive column contribution
under the stronger equality condition `ν_{l1j} = ... = ν_{l(j-1)j} ≤ ν_l`. -/
noncomputable def restrictiveExpTozEntry {N : ℕ} (m : NScheme N) (p : ℕ) (j : Fin N) : ℚ :=
  if _ : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m then
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else if j.val = 2 then
      let v01 := padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩)
      let v02 := padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩)
      let v12 := padicValInt p (m ⟨1, by omega⟩ ⟨2, by omega⟩)
      if 0 < v02 ∧ v02 = v12 ∧ v02 = v01 then 1 else 0
    else
      if 0 < nuJ p m j ∧
          (∀ i : Fin N, i < j → padicValInt p (m i j) = nuJ p m j) ∧ nuJ p m j ≤ nuL p m then
        (p : ℚ) ^ ((nuJ p m j : ℤ) - (nuL p m : ℤ))
      else 0
  else 0

/-- Sum of `restrictiveExpTozEntry` over `j : Fin N`. -/
noncomputable def restrictiveExpToz {N : ℕ} (m : NScheme N) (p : ℕ) : ℚ :=
  ∑ j : Fin N, restrictiveExpTozEntry m p j

/-- **Refutation of `Corollary` Part (2) (`kesisen.tex:899-903`) — Zero divisor**: on `ex3` (which
satisfies `AllNonzero`, `HasTriangle`, `HasSquare`, `HasCircledast`, and `RealizableOnTorus`),
at `p = 3` (`3 ∣ g123 ex3`) and `j = 3`, the side condition `∀ i < 3, ν_{3i3} = ν_{3,3} ≤ ν_3`
holds yet the denominator `ν_{3,3} - ν_3 + 1` vanishes. -/
theorem cor_restrictive_toz_zero_div :
    ex3.AllNonzero ∧ HasTriangle ex3 ∧ HasSquare ex3 ∧ HasCircledast ex3 ∧
    RealizableOnTorus ex3 ∧ (3 : ℕ).Prime ∧ 3 ∣ g123 ex3 ∧
    (∀ i : Fin 4, i < 3 → padicValInt 3 (ex3 i 3) = nuJ 3 ex3 3) ∧
    nuJ 3 ex3 3 ≤ nuL 3 ex3 ∧
    (nuJ 3 ex3 3 : ℚ) - (nuL 3 ex3 : ℚ) + 1 = 0 := by
  have hg : g123 ex3 = 9 := by
    rw [g123_eq_fin ex3 (by decide) 0 1 2 rfl rfl rfl]; simp [ex3_def]
  have hnuL : nuL 3 ex3 = 2 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have h03 : ex3 0 3 = 6 := by simp [ex3_def]
  have h13 : ex3 1 3 = 3 := by simp [ex3_def]
  have h23 : ex3 2 3 = -3 := by simp [ex3_def]
  have pv6 : padicValInt 3 (ex3 0 3) = 1 := by
    rw [h03]; exact pvInt_eq (by decide) (by decide) (show (3 : ℤ) ^ 1 ∣ 6 by decide) (by decide)
  have pv3 : padicValInt 3 (ex3 1 3) = 1 := by
    rw [h13]; exact pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pvn3 : padicValInt 3 (ex3 2 3) = 1 := by
    rw [h23]; exact pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have hnuJ : nuJ 3 ex3 3 = 1 := by
    rw [nuJ_eq_min_ge_three (by decide) ex3 3 (by decide)]
    change min (padicValInt 3 (ex3 0 3)) (min (padicValInt 3 (ex3 1 3))
      (padicValInt 3 (ex3 2 3))) = 1
    rw [pv6, pv3, pvn3]; decide
  refine ⟨ex3_allNonzero, ex3_hasTriangle, ex3_hasSquare, ex3_hasCircledast,
    ex3_realizableOnTorus, Nat.prime_three, by rw [hg]; decide, fun i hi ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · change padicValInt 3 (ex3 0 3) = _; rw [pv6, hnuJ]
    · change padicValInt 3 (ex3 1 3) = _; rw [pv3, hnuJ]
    · change padicValInt 3 (ex3 2 3) = _; rw [pvn3, hnuJ]
    · exact absurd hi (by decide)
  · rw [hnuJ, hnuL]; omega
  · rw [hnuJ, hnuL]; norm_num

private lemma restrictiveEntry_le_tozEntry {N : ℕ} (m : NScheme N) (p : ℕ) (j : Fin N) :
    restrictiveExpTozEntry m p j ≤ tozEntry m p j := by
  rw [restrictiveExpTozEntry, tozEntry_def]; dsimp only
  by_cases hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m
  · rw [dite_eq_left hc, dite_eq_left hc]
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases h1 : j.val = 1
      · simp [h1]
      · by_cases h2 : j.val = 2
        · simp [h2]
        · simp only [h0, h1, h2, ite_false]
          split_ifs with hc_exp hc_toz
          · have hi0 : (⟨0, by have := hc.2.1; omega⟩ : Fin N) < j := by
              simp only [Fin.lt_def]; omega
            rw [hc_exp.2.1 _ hi0]
          · exfalso
            have hi0 : (⟨0, by have := hc.2.1; omega⟩ : Fin N) < j := by
              simp only [Fin.lt_def]; omega
            have hi1 : (⟨1, by have := hc.2.1; omega⟩ : Fin N) < j := by
              simp only [Fin.lt_def]; omega
            have hi2 : (⟨2, by have := hc.2.1; omega⟩ : Fin N) < j := by
              simp only [Fin.lt_def]; omega
            exact hc_toz ⟨(hc_exp.2.1 _ hi0).symm ▸ hc_exp.1,
              (hc_exp.2.1 _ hi0).trans (hc_exp.2.1 _ hi1).symm,
              (hc_exp.2.1 _ hi0).trans (hc_exp.2.1 _ hi2).symm,
              (hc_exp.2.1 _ hi0).symm ▸ hc_exp.2.2⟩
          · exact zpow_nonneg (Nat.cast_nonneg _) _
          · exact le_rfl
  · rw [dite_eq_right hc, dite_eq_right hc]

/-- **Refutation of `Corollary` Part (2) (`kesisen.tex:897-903`) — Fails `Theorem torus`**:
for every `N ≥ 5`, `sufScheme N` satisfies `AllNonzero`, `HasTriangle`, `HasSquare`,
`HasCircledast`, AND both `restrictiveToz < p` (even under `/ 0 = 0`) and `restrictiveExpToz < p`
for every prime `p < N`, while `¬ RealizableOnTorus (sufScheme N)`. -/
theorem cor_restrictive_toz_fails_theorem {N : ℕ} (hN : 5 ≤ N) :
    ∃ m : NScheme N, m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ HasCircledast m ∧
      (∀ p : ℕ, p.Prime → p < N → restrictiveToz m p < (p : ℚ)) ∧
      (∀ p : ℕ, p.Prime → p < N → restrictiveExpToz m p < (p : ℚ)) ∧
      ¬ RealizableOnTorus m := by
  let m := sufScheme N
  obtain ⟨hnz, htri, hsq, hcir⟩ := sufScheme_props hN
  have h1 : ∀ p : ℕ, p.Prime → p < N → restrictiveExpToz m p < (p : ℚ) := fun p hp hpN ↦
    lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ restrictiveEntry_le_tozEntry m p j)
      (by rw [← toz_def]; exact (hasCircledast_def m).mp hcir p hp hpN)
  have hent : ∀ a b : Fin N, m a b = 2 * (sufVecs N a 0 * sufVecs N b 1 -
      sufVecs N a 1 * sufVecs N b 0) := fun a b ↦ sufScheme_apply a b
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩; let i3 : Fin N := ⟨3, by omega⟩
  let i4 : Fin N := ⟨4, by omega⟩
  have hm01 : m i0 i1 = 8 := by simp [hent, sufVecs, i0, i1]
  have hm02 : m i0 i2 = 16 := by simp [hent, sufVecs, i0, i2]
  have hm12 : m i1 i2 = 8 := by simp [hent, sufVecs, i1, i2]
  have hm03 : m i0 i3 = 2 := by simp [hent, sufVecs, i0, i3]
  have hm13 : m i1 i3 = 2 := by simp [hent, sufVecs, i1, i3]
  have hm23 : m i2 i3 = 2 := by simp [hent, sufVecs, i2, i3]
  have hm04 : m i0 i4 = 2 := by simp [hent, sufVecs, i0, i4]
  have hm14 : m i1 i4 = -6 := by simp [hent, sufVecs, i1, i4]
  have hm24 : m i2 i4 = -14 := by simp [hent, sufVecs, i2, i4]
  have hg : g123 m = 8 := by
    rw [g123_eq_fin m (by omega) i0 i1 i2 rfl rfl rfl, hm01, hm02]; decide
  have hnuL : nuL 2 m = 3 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have h2 : ∀ p : ℕ, p.Prime → p < N → restrictiveToz m p < (p : ℚ) := fun p hp _ ↦ by
    by_cases hp2 : p = 2
    · subst hp2
      have hcond : Nat.Prime 2 ∧ 3 ≤ N ∧ 1 < g123 m ∧ 2 ∣ g123 m :=
        ⟨Nat.prime_two, by omega, by rw [hg]; decide, by rw [hg]; decide⟩
      let S : Finset (Fin N) := {i0, i1, i2, i3, i4}
      have hzero : ∀ j ∈ Finset.univ, j ∉ S → restrictiveTozEntry m 2 j = 0 := fun j _ hjS ↦ by
        have hj5 : 5 ≤ j.val := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2, i3, i4]
            at hjS; omega
        rw [restrictiveTozEntry, dite_eq_left hcond,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have h0j : m i0 j = 16 * ((j.val : ℤ) - 3) := by
          rw [hent]; simp only [sufVecs, i0, show ¬ (j.val = 0) by omega,
            show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega,
            show ¬ (j.val = 3) by omega, show ¬ (j.val = 4) by omega, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have h1j : m i1 j = 8 * (2 * (j.val : ℤ) - 7) := by
          rw [hent]; simp only [sufVecs, i1, show ¬ (j.val = 0) by omega,
            show ¬ (j.val = 1) by omega, show ¬ (j.val = 2) by omega,
            show ¬ (j.val = 3) by omega, show ¬ (j.val = 4) by omega, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
        have hge4 : 4 ≤ padicValInt 2 (m i0 j) :=
          ((padicValInt_dvd_iff_of_ne_one Nat.prime_two.ne_one 4 _).mp
            ⟨(j.val : ℤ) - 3, by rw [h0j]; ring⟩).resolve_left
              (m.allNonzero_ne hnz (Fin.ne_of_val_ne (by dsimp [i0]; omega)))
        have hpv1 : padicValInt 2 (m i1 j) = 3 :=
          pvInt_eq (by decide) (by rw [h1j]; omega) ⟨2 * (j.val : ℤ) - 7, by rw [h1j]; ring⟩
            fun ⟨q, hq⟩ ↦ by rw [h1j] at hq; omega
        have hnu_le : nuJ 2 m j ≤ 3 := by
          rw [nuJ_eq_min_ge_three (by omega) m 2 (by omega),
            show (⟨1, by omega⟩ : Fin N) = i1 from rfl, hpv1]
          exact (min_le_right _ _).trans (min_le_left _ _)
        rw [ite_eq_right fun h ↦ by
          have := h.1 i0 (by simp only [Fin.lt_def, i0]; omega)
          omega]
      rw [restrictiveToz, ← Finset.sum_subset (Finset.subset_univ S) hzero]
      have h01234 : i0 ∉ ({i1, i2, i3, i4} : Finset (Fin N)) ∧
          i1 ∉ ({i2, i3, i4} : Finset (Fin N)) ∧ i2 ∉ ({i3, i4} : Finset (Fin N)) ∧
          i3 ∉ ({i4} : Finset (Fin N)) := by
        simp [Fin.ext_iff, i0, i1, i2, i3, i4]
      rw [Finset.sum_insert h01234.1, Finset.sum_insert h01234.2.1,
        Finset.sum_insert h01234.2.2.1, Finset.sum_insert h01234.2.2.2, Finset.sum_singleton]
      have pv2 : padicValInt 2 (2 : ℤ) = 1 :=
        pvInt_eq (by decide) (by decide) (by decide) (by decide)
      have pv8 : padicValInt 2 (8 : ℤ) = 3 :=
        pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 3 ∣ 8 by decide) (by decide)
      have pv16 : padicValInt 2 (16 : ℤ) = 4 :=
        pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 4 ∣ 16 by decide) (by decide)
      have pvn6 : padicValInt 2 (-6 : ℤ) = 1 :=
        pvInt_eq (by decide) (by decide) (by decide) (by decide)
      have pvn14 : padicValInt 2 (-14 : ℤ) = 1 :=
        pvInt_eq (by decide) (by decide) (by decide) (by decide)
      have e0 : restrictiveTozEntry m 2 i0 = 0 := by simp [restrictiveTozEntry, hcond, i0]
      have e1 : restrictiveTozEntry m 2 i1 = 1 := by simp [restrictiveTozEntry, hcond, i1]
      have e2 : restrictiveTozEntry m 2 i2 = 0 := by
        rw [restrictiveTozEntry, dite_eq_left hcond, ite_eq_right (by simp [i2]),
          ite_eq_right (by simp [i2]), ite_eq_left (by simp [i2])]
        have e01 : (⟨0, by omega⟩ : Fin N) = i0 := rfl
        have e11 : (⟨1, by omega⟩ : Fin N) = i1 := rfl
        have e21 : (⟨2, by omega⟩ : Fin N) = i2 := rfl
        dsimp only; rw [e01, e11, e21, hm01, hm02, hm12, pv8, pv16]; norm_num
      have hnuJ3 : nuJ 2 m i3 = 1 := by
        rw [nuJ_eq_min_ge_three (by omega) m 2 (by simp [i3])]
        have e01 : (⟨0, by omega⟩ : Fin N) = i0 := rfl
        have e11 : (⟨1, by omega⟩ : Fin N) = i1 := rfl
        have e21 : (⟨2, by omega⟩ : Fin N) = i2 := rfl
        rw [e01, e11, e21, hm03, hm13, hm23, pv2]; decide
      have e3 : restrictiveTozEntry m 2 i3 = -1 := by
        rw [restrictiveTozEntry, dite_eq_left hcond, ite_eq_right (by simp [i3]),
          ite_eq_right (by simp [i3]), ite_eq_right (by simp [i3]), ite_eq_left ?_, hnuJ3, hnuL]
        · norm_num
        · refine ⟨fun i hi ↦ ?_, by rw [hnuJ3, hnuL]; decide⟩
          rcases (by simp only [Fin.lt_def, Fin.ext_iff, i0, i1, i2, i3] at hi ⊢; omega :
            i = i0 ∨ i = i1 ∨ i = i2) with rfl | rfl | rfl
          · rw [hm03, pv2, hnuJ3]
          · rw [hm13, pv2, hnuJ3]
          · rw [hm23, pv2, hnuJ3]
      have hnuJ4 : nuJ 2 m i4 = 1 := by
        rw [nuJ_eq_min_ge_three (by omega) m 2 (by simp [i4])]
        have e01 : (⟨0, by omega⟩ : Fin N) = i0 := rfl
        have e11 : (⟨1, by omega⟩ : Fin N) = i1 := rfl
        have e21 : (⟨2, by omega⟩ : Fin N) = i2 := rfl
        rw [e01, e11, e21, hm04, hm14, hm24, pv2, pvn6, pvn14]; decide
      have e4 : restrictiveTozEntry m 2 i4 = -1 := by
        rw [restrictiveTozEntry, dite_eq_left hcond, ite_eq_right (by simp [i4]),
          ite_eq_right (by simp [i4]), ite_eq_right (by simp [i4]), ite_eq_left ?_, hnuJ4, hnuL]
        · norm_num
        · refine ⟨fun i hi ↦ ?_, by rw [hnuJ4, hnuL]; decide⟩
          rcases (by simp only [Fin.lt_def, Fin.ext_iff, i0, i1, i2, i3, i4] at hi ⊢; omega :
            i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3) with rfl | rfl | rfl | rfl
          · rw [hm04, pv2, hnuJ4]
          · rw [hm14, pvn6, hnuJ4]
          · rw [hm24, pvn14, hnuJ4]
          · have hm34 : m i3 i4 = -2 := by simp [hent, sufVecs, i3, i4]
            have pvn2 : padicValInt 2 (-2 : ℤ) = 1 := by rw [padicValInt_neg_eq]; exact pv2
            rw [hm34, pvn2, hnuJ4]
      rw [e0, e1, e2, e3, e4]; norm_num
    · have hndvd : ¬ p ∣ g123 m := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by simpa [hg] using hd : p ∣ 2 ^ 3)))
      have h0 : restrictiveToz m p = 0 := by
        rw [restrictiveToz, Finset.sum_eq_zero]
        intro j _; rw [restrictiveTozEntry, dite_eq_right (fun h ↦ hndvd h.2.2.2)]
      rw [h0]; exact_mod_cast hp.pos
  exact ⟨m, hnz, htri, hsq, hcir, h2, h1, sufScheme_not_realizable hN⟩

/-! ### 4. Repairable Source Discrepancy Counterexamples -/

private lemma scheme4_pv_table (p : ℕ) (m : NScheme 4) (t : Fin 4 → Fin 4 → ℕ)
    (ht_diag : ∀ a : Fin 4, t a a = 0) (ht_symm : ∀ a b : Fin 4, t b a = t a b)
    (h01 : padicValInt p (m 0 1) = t 0 1) (h02 : padicValInt p (m 0 2) = t 0 2)
    (h12 : padicValInt p (m 1 2) = t 1 2) (h03 : padicValInt p (m 0 3) = t 0 3)
    (h13 : padicValInt p (m 1 3) = t 1 3) (h23 : padicValInt p (m 2 3) = t 2 3)
    (a b : Fin 4) : padicValInt p (m a b) = t a b := by
  have upper : ∀ x y : Fin 4, x < y → padicValInt p (m x y) = t x y := by
    intro x y hxy
    rcases (by revert x y hxy; decide :
        (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨
        (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01
    · exact h02
    · exact h12
    · exact h03
    · exact h13
    · exact h23
  rcases lt_trichotomy a b with h | rfl | h
  · exact upper a b h
  · rw [NScheme.diag, ht_diag]; simp
  · rw [NScheme.skew _ b a, padicValInt_neg_eq, ht_symm]; exact upper b a h

/-- Counterexample 1 to `Lemma alldiv` (`kesisen.tex:669-673`): `scheme4 4 2 2 2 18 8` satisfies
`AllNonzero`, `HasTriangle`, `HasSquare`, and `RealizableOnTorus`, yet its `2`-adic valuations
`(2; 1, 1; 1, 1, 3)` realize the omitted pattern `(u; ν_l, ν_l; ν_l, ν_l, v)` (`u ≥ ν_l < v`)
and match none of the four listed patterns under any permutation of `{0, 1, 2}` fixing `3`. -/
theorem alldiv_omitted_case_counterexample :
    let m := NScheme.scheme4 4 2 2 2 18 8
    m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ RealizableOnTorus m ∧
    ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 →
      let m' := m.perm σ; let ν := nuL 2 m
      let u01 := padicValInt 2 (m' 0 1); let u02 := padicValInt 2 (m' 0 2)
      let u12 := padicValInt 2 (m' 1 2); let u03 := padicValInt 2 (m' 0 3)
      let u13 := padicValInt 2 (m' 1 3); let u23 := padicValInt 2 (m' 2 3)
      ¬ (u02 = ν ∧ u12 = ν ∧
          ((u03 > u01 ∧ u13 = u01 ∧ u23 = ν ∧ u03 > u01 ∧ u01 ≥ ν) ∨
           (u01 > u03 ∧ u03 = u13 ∧ u23 = ν ∧ u03 ≥ ν) ∨
           (u01 = ν ∧ u03 > ν ∧ u13 = ν ∧ u23 = ν) ∨
           (u03 = u13 ∧ u03 = u23 ∧ u03 ≤ ν ∧ u01 ≥ ν))) := by
  let m := NScheme.scheme4 4 2 2 2 18 8
  have hreal : RealizableOnTorus m := by
    let v : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![11, 4], ![5, 2], ![1, 2] ]
    refine realizableOnTorus_of_vectors m v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
    · fin_cases i
      · exact isPrimitiveVec_of_eq_one 0 rfl
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
      · exact isPrimitiveVec_of_eq_one 0 rfl
    · fin_cases i <;> fin_cases j <;> simp_all [v, m]
  have hnz : m.AllNonzero := (m.allNonzero_def).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [m]
  have hg : g123 m = 2 := by
    rw [g123_eq_fin m (by decide) 0 1 2 rfl rfl rfl]
    simp only [m, NScheme.scheme4_01, NScheme.scheme4_02]; decide
  have hnu : nuL 2 m = 1 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have pv2 : padicValInt 2 (2 : ℤ) = 1 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv4 : padicValInt 2 (4 : ℤ) = 2 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv8 : padicValInt 2 (8 : ℤ) = 3 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv18 : padicValInt 2 (18 : ℤ) = 1 :=
    pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 1 ∣ 18 by decide) (by decide)
  refine ⟨hnz, hreal.hasTriangle hnz, hreal.hasSquare, hreal, fun σ hσ3 ↦ ?_⟩
  have hm01 : padicValInt 2 (m 0 1) = 2 := by simp [m, pv4]
  have hm02 : padicValInt 2 (m 0 2) = 1 := by simp [m, pv2]
  have hm12 : padicValInt 2 (m 1 2) = 1 := by simp [m, pv2]
  have hm03 : padicValInt 2 (m 0 3) = 1 := by simp [m, pv2]
  have hm13 : padicValInt 2 (m 1 3) = 1 := by simp [m, pv18]
  have hm23 : padicValInt 2 (m 2 3) = 3 := by simp [m, pv8]
  dsimp only [m] at hm01 hm02 hm12 hm03 hm13 hm23
  let t : Fin 4 → Fin 4 → ℕ := ![ ![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 3], ![1, 1, 3, 0] ]
  have hpv_eq := scheme4_pv_table 2 (NScheme.scheme4 4 2 2 2 18 8) t
    (by decide) (by decide) hm01 hm02 hm12 hm03 hm13 hm23
  have hne0 : σ 0 ≠ 3 := hσ3 ▸ σ.injective.ne (by decide)
  have hne1 : σ 1 ≠ 3 := hσ3 ▸ σ.injective.ne (by decide)
  have hne2 : σ 2 ≠ 3 := hσ3 ▸ σ.injective.ne (by decide)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  dsimp only
  rw [hnu]
  simp only [NScheme.perm_apply, hσ3, hpv_eq]
  have hdec : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → x ≠ 3 → y ≠ 3 → z ≠ 3 →
      ¬ (t x z = 1 ∧ t y z = 1 ∧
          ((t x 3 > t x y ∧ t y 3 = t x y ∧ t z 3 = 1 ∧ t x 3 > t x y ∧ t x y ≥ 1) ∨
           (t x y > t x 3 ∧ t x 3 = t y 3 ∧ t z 3 = 1 ∧ t x 3 ≥ 1) ∨
           (t x y = 1 ∧ t x 3 > 1 ∧ t y 3 = 1 ∧ t z 3 = 1) ∨
           (t x 3 = t y 3 ∧ t x 3 = t z 3 ∧ t x 3 ≤ 1 ∧ t x y ≥ 1))) := by
    intro x y z hxy hxz hyz hx hy hz
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first
        | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz
        | exact absurd rfl hx  | exact absurd rfl hy  | exact absurd rfl hz
        | decide
  exact hdec (σ 0) (σ 1) (σ 2) h01 h02 h12 hne0 hne1 hne2

/-- Counterexample 2 to `Lemma alldiv` (`kesisen.tex:669-673`): `scheme4 9 3 3 9 18 3` satisfies
`AllNonzero`, `HasTriangle`, `HasSquare`, and `RealizableOnTorus`, yet its `3`-adic valuations
`(2; 1, 1; 2, 2, 1)` have `u = v = 2`, failing the strict inequality `u > v` in all four listed
patterns under every permutation of `{0, 1, 2}` fixing `3`. -/
theorem alldiv_strict_ineq_counterexample :
    let m := NScheme.scheme4 9 3 3 9 18 3
    m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ RealizableOnTorus m ∧
    ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 →
      let m' := m.perm σ; let ν := nuL 3 m
      let u01 := padicValInt 3 (m' 0 1); let u02 := padicValInt 3 (m' 0 2)
      let u12 := padicValInt 3 (m' 1 2); let u03 := padicValInt 3 (m' 0 3)
      let u13 := padicValInt 3 (m' 1 3); let u23 := padicValInt 3 (m' 2 3)
      ¬ (u02 = ν ∧ u12 = ν ∧
          ((u03 > u01 ∧ u13 = u01 ∧ u23 = ν ∧ u01 ≥ ν) ∨
           (u01 > u03 ∧ u03 = u13 ∧ u23 = ν ∧ u03 ≥ ν) ∨
           (u01 = ν ∧ u03 > ν ∧ u13 = ν ∧ u23 = ν) ∨
           (u03 = u13 ∧ u03 = u23 ∧ u03 ≤ ν ∧ u01 ≥ ν))) := by
  let m := NScheme.scheme4 9 3 3 9 18 3
  have hreal : RealizableOnTorus m := by
    let v : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![4, 9], ![1, 3], ![2, 9] ]
    refine realizableOnTorus_of_vectors m v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
    · fin_cases i
      · exact isPrimitiveVec_of_eq_one 0 rfl
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
      · exact isPrimitiveVec_of_eq_one 0 rfl
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
    · fin_cases i <;> fin_cases j <;> simp_all [v, m]
  have hnz : m.AllNonzero := (m.allNonzero_def).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [m]
  have hg : g123 m = 3 := by
    rw [g123_eq_fin m (by decide) 0 1 2 rfl rfl rfl]
    simp only [m, NScheme.scheme4_01, NScheme.scheme4_02]; decide
  have hnu : nuL 3 m = 1 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have pv3 : padicValInt 3 (3 : ℤ) = 1 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv9 : padicValInt 3 (9 : ℤ) = 2 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv18 : padicValInt 3 (18 : ℤ) = 2 :=
    pvInt_eq (by decide) (by decide) (show (3 : ℤ) ^ 2 ∣ 18 by decide) (by decide)
  refine ⟨hnz, hreal.hasTriangle hnz, hreal.hasSquare, hreal, fun σ hσ3 ↦ ?_⟩
  have hm01 : padicValInt 3 (m 0 1) = 2 := by simp [m, pv9]
  have hm02 : padicValInt 3 (m 0 2) = 1 := by simp [m, pv3]
  have hm12 : padicValInt 3 (m 1 2) = 1 := by simp [m, pv3]
  have hm03 : padicValInt 3 (m 0 3) = 2 := by simp [m, pv9]
  have hm13 : padicValInt 3 (m 1 3) = 2 := by simp [m, pv18]
  have hm23 : padicValInt 3 (m 2 3) = 1 := by simp [m, pv3]
  dsimp only [m] at hm01 hm02 hm12 hm03 hm13 hm23
  let t : Fin 4 → Fin 4 → ℕ := ![ ![0, 2, 1, 2], ![2, 0, 1, 2], ![1, 1, 0, 1], ![2, 2, 1, 0] ]
  have hpv_eq := scheme4_pv_table 3 (NScheme.scheme4 9 3 3 9 18 3) t
    (by decide) (by decide) hm01 hm02 hm12 hm03 hm13 hm23
  have hne0 : σ 0 ≠ 3 := hσ3 ▸ σ.injective.ne (by decide)
  have hne1 : σ 1 ≠ 3 := hσ3 ▸ σ.injective.ne (by decide)
  have hne2 : σ 2 ≠ 3 := hσ3 ▸ σ.injective.ne (by decide)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  dsimp only
  rw [hnu]
  simp only [NScheme.perm_apply, hσ3, hpv_eq]
  have hdec : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → x ≠ 3 → y ≠ 3 → z ≠ 3 →
      ¬ (t x z = 1 ∧ t y z = 1 ∧
          ((t x 3 > t x y ∧ t y 3 = t x y ∧ t z 3 = 1 ∧ t x y ≥ 1) ∨
           (t x y > t x 3 ∧ t x 3 = t y 3 ∧ t z 3 = 1 ∧ t x 3 ≥ 1) ∨
           (t x y = 1 ∧ t x 3 > 1 ∧ t y 3 = 1 ∧ t z 3 = 1) ∨
           (t x 3 = t y 3 ∧ t x 3 = t z 3 ∧ t x 3 ≤ 1 ∧ t x y ≥ 1))) := by
    intro x y z hxy hxz hyz hx hy hz
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first
        | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz
        | exact absurd rfl hx  | exact absurd rfl hy  | exact absurd rfl hz
        | decide
  exact hdec (σ 0) (σ 1) (σ 2) h01 h02 h12 hne0 hne1 hne2

/-- Literal formula `min_{1 ≤ i < min(3, j)} ν_p(m_{ij})` from `kesisen.tex:323` (1-indexed),
which omits `i = 3` (`0`-indexed `2`) for `j ≥ 4`. -/
noncomputable def literalNuJ (p : ℕ) {N : ℕ} (m : NScheme N) (j : Fin N) : ℕ :=
  if _ : 3 ≤ N then
    if j.val = 1 then padicValInt p (m ⟨0, by omega⟩ j)
    else if 2 ≤ j.val then
      min (padicValInt p (m ⟨0, by omega⟩ j)) (padicValInt p (m ⟨1, by omega⟩ j))
    else 0
  else 0

/-- Counterexample to the literal `nuJ` index bound `1 ≤ i < min(3, j)` (`kesisen.tex:323, 667`):
`scheme4 4 2 2 4 16 6` satisfies `AllNonzero`, `HasTriangle`, `HasSquare`, `RealizableOnTorus`,
and `nuL 2 m < padicValInt 2 (m 0 3)`, yet `literalNuJ 2 m 3 = 2 ≠ 1 = nuL 2 m` (whereas
the repaired `nuJ 2 m 3 = 1 = nuL 2 m`). -/
theorem literal_nuJ_counterexample :
    let m := NScheme.scheme4 4 2 2 4 16 6
    m.AllNonzero ∧ HasTriangle m ∧ HasSquare m ∧ RealizableOnTorus m ∧
    nuL 2 m < padicValInt 2 (m 0 3) ∧
    literalNuJ 2 m 3 ≠ nuL 2 m ∧ nuJ 2 m 3 = nuL 2 m := by
  let m := NScheme.scheme4 4 2 2 4 16 6
  have hreal : RealizableOnTorus m := by
    let v : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![3, 4], ![1, 2], ![-1, 4] ]
    refine realizableOnTorus_of_vectors m v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
    · fin_cases i
      · exact isPrimitiveVec_of_eq_one 0 rfl
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
      · exact isPrimitiveVec_of_eq_one 0 rfl
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
    · fin_cases i <;> fin_cases j <;> simp_all [v, m]
  have hnz : m.AllNonzero := (m.allNonzero_def).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [m]
  have hg : g123 m = 2 := by
    rw [g123_eq_fin m (by decide) 0 1 2 rfl rfl rfl]
    simp only [m, NScheme.scheme4_01, NScheme.scheme4_02]; decide
  have hnu : nuL 2 m = 1 := by
    rw [nuL_def, hg]; exact pvNat_eq (by decide) (by decide) (by decide) (by decide)
  have pv4 : padicValInt 2 (4 : ℤ) = 2 := pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv6 : padicValInt 2 (6 : ℤ) = 1 :=
    pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 1 ∣ 6 by decide) (by decide)
  have pv16 : padicValInt 2 (16 : ℤ) = 4 :=
    pvInt_eq (by decide) (by decide) (show (2 : ℤ) ^ 4 ∣ 16 by decide) (by decide)
  have hm03 : padicValInt 2 (m 0 3) = 2 := by simp [m, pv4]
  have hm13 : padicValInt 2 (m 1 3) = 4 := by simp [m, pv16]
  have hm23 : padicValInt 2 (m 2 3) = 1 := by simp [m, pv6]
  have hlit : literalNuJ 2 m 3 = 2 := by
    simp only [literalNuJ, show (3 : ℕ) ≤ 4 by decide, ↓reduceDIte,
      show ¬ ((3 : Fin 4).val = 1) by decide, show (2 : ℕ) ≤ (3 : Fin 4).val by decide,
      ↓reduceIte]
    change min (padicValInt 2 (m 0 3)) (padicValInt 2 (m 1 3)) = 2
    rw [hm03, hm13]; decide
  have hrep : nuJ 2 m 3 = 1 := by
    rw [nuJ_eq_min_ge_three (by decide) m 2 (by decide)]
    change min (padicValInt 2 (m 0 3)) (min (padicValInt 2 (m 1 3)) (padicValInt 2 (m 2 3))) = 1
    rw [hm03, hm13, hm23]; decide
  refine ⟨hnz, hreal.hasTriangle hnz, hreal.hasSquare, hreal, ?_, ?_, ?_⟩
  · rw [hm03, hnu]; decide
  · rw [hlit, hnu]; decide
  · rw [hrep, hnu]

/-- Counterexample 1 to `Proposition n1cozum` (`kesisen.tex:408-412`): for `m = 1`, `PairSol 1`
is nonempty (`solRep 1 0`) and has `Nat.totient 1 = 1` `SL(2, ℤ)`-orbit, yet no `r : ℤ` satisfies
`0 < r < 1`. -/
theorem n1cozum_one_counterexample :
    Nonempty (PairSol 1) ∧ (∀ r : ℤ, ¬ (0 < r ∧ r < 1)) ∧
    Nat.card (MulAction.orbitRel.Quotient (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol 1)) = 1 :=
  ⟨⟨solRep 1 0 (by simp)⟩, fun _ ⟨h1, h2⟩ ↦ by omega,
    by rw [card_pairSolQuotient (by decide)]; decide⟩

/-- Counterexample 2 to `Proposition n1cozum` (`kesisen.tex:408-412`): for negative `m = -3`,
`PairSol (-3)` is nonempty (`solRep (-3) 1`) and has `Nat.totient 3 = 2` `SL(2, ℤ)`-orbits, yet no
`r : ℤ` satisfies `0 < r < -3`. -/
theorem n1cozum_neg_counterexample :
    Nonempty (PairSol (-3)) ∧ (∀ r : ℤ, ¬ (0 < r ∧ r < -3)) ∧
    Nat.card (MulAction.orbitRel.Quotient (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol (-3))) =
      2 :=
  ⟨⟨solRep (-3) 1 (by simp)⟩, fun _ ⟨h1, h2⟩ ↦ by omega,
    by rw [card_pairSolQuotient (by decide)]; decide⟩

/-- Counterexample 1 to `(a; b, 0)` non-realizability (`kesisen.tex:290`): `(1; -1, 0)` has
nonzero `a = 1 > b = -1` (and `a ≠ b` as in `kesisen.tex:580`), yet is realizable on a torus
(`minGenus = 1`). -/
theorem ab0_gt_counterexample :
    let m := NScheme.scheme3 1 (-1) 0
    (1 : ℤ) ≠ 0 ∧ (-1 : ℤ) ≠ 0 ∧ (-1 : ℤ) < 1 ∧ (1 : ℤ) ≠ -1 ∧
    RealizableOnTorus m ∧ minGenus m = 1 := by
  let m := NScheme.scheme3 1 (-1) 0
  have hreal : RealizableOnTorus m := (realizableOnTorus_scheme3_ab0_iff 1 (-1)).mpr (by decide)
  have hmin : minGenus m = 1 := le_antisymm
    (minGenus_le_of_realizableOnGenus (realizableOnTorus_def m |>.mp hreal)) <| by
      by_contra hlt
      have h0 : minGenus m = 0 := by omega
      rw [minGenus_eq_zero_iff] at h0
      have heq := congrFun (congrFun (congrArg DFunLike.coe h0) 0) 1
      simp [m] at heq
  exact ⟨by decide, by decide, by decide, by decide, hreal, hmin⟩

/-- Counterexample 2 to `kesisen.tex:580` (`(a; b, 0)` has `g = 2 ↔ a ≠ b`): `(1; 0, 0)` has
`a = 1 ≠ 0 = b` yet is realizable on a torus (`minGenus = 1 ≠ 2`). -/
theorem ab0_ne_counterexample :
    let m := NScheme.scheme3 1 0 0
    (1 : ℤ) ≠ 0 ∧ RealizableOnTorus m ∧ minGenus m = 1 := by
  let m := NScheme.scheme3 1 0 0
  have hreal : RealizableOnTorus m :=
    (realizableOnTorus_scheme3_ab0_iff 1 0).mpr (Or.inr (Or.inl rfl))
  have hmin : minGenus m = 1 := le_antisymm
    (minGenus_le_of_realizableOnGenus (realizableOnTorus_def m |>.mp hreal)) <| by
      by_contra hlt
      have h0 : minGenus m = 0 := by omega
      rw [minGenus_eq_zero_iff] at h0
      have heq := congrFun (congrFun (congrArg DFunLike.coe h0) 0) 1
      simp [m] at heq
  exact ⟨by decide, hreal, hmin⟩

/-- Counterexample to `Proposition herdurum`(i) (`kesisen.tex:531`): `scheme3 1 1 1` has
nonzero entries, satisfies `HasTriangle`, `HasCircledast`, and `RealizableOnTorus`, yet fails
`HasCircledast2`. -/
theorem herdurum_circledast2_counterexample :
    let m := NScheme.scheme3 1 1 1
    m.AllNonzero ∧ HasTriangle m ∧ HasCircledast m ∧ RealizableOnTorus m ∧ ¬ HasCircledast2 m := by
  let m := NScheme.scheme3 1 1 1
  have hreal : RealizableOnTorus m := by
    refine realizableOnTorus_of_vectors m ![ ![1, 0], ![0, 1], ![-1, 1] ]
      (fun i ↦ Or.inr (by fin_cases i <;> [exact isPrimitiveVec_of_eq_one 0 rfl;
        exact isPrimitiveVec_of_eq_one 1 rfl; exact isPrimitiveVec_of_eq_one 1 rfl]))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [m])
  have hnz : m.AllNonzero := (m.allNonzero_def).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [m]
  have htri : HasTriangle m := hreal.hasTriangle hnz
  have hcir : HasCircledast m := (hasCircledast_three_iff hnz).mpr fun h2 ↦ by
    have hg : g123 m = 1 := by rw [g123_eq_fin m le_rfl 0 1 2 rfl rfl rfl]; simp [m]
    rw [hg] at h2; omega
  have hnc2 : ¬ HasCircledast2 m := fun hc2 ↦ by
    have hf := (hasCircledast2_def m).mp hc2 0 1 2 (by decide) (by decide)
    rw [hasTripleCircledast2_def] at hf
    simp [m, padicValInt.one] at hf
  exact ⟨hnz, htri, hcir, hreal, hnc2⟩

/-- Counterexample 1 to coprime-shift `Lemma L603` (`kesisen.tex:603-608`): when `c = 0`, even
though `0 ≡ 4 [ZMOD 2]`, no `κ : ℤ` makes `0 - κ`, `4 - κ`, `0` pairwise coprime. -/
theorem l603_c_zero_counterexample :
    (0 : ℤ) ≡ 4 [ZMOD 2] ∧
    ¬ ∃ κ : ℤ, Int.gcd (0 - κ) (4 - κ) = 1 ∧ Int.gcd (0 - κ) 0 = 1 ∧
      Int.gcd (4 - κ) 0 = 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨κ, _, h0, h4⟩
  rw [Int.gcd_zero_right] at h0 h4
  omega

/-- Counterexample 2 to coprime-shift `Lemma L603` (`kesisen.tex:603-608`): for `a = 2, b = 4,
c = 5`, both `κ = 1` and `κ = 3` make `2 - κ, 4 - κ, 5` pairwise coprime, while
`¬ (1 ≡ 3 [ZMOD 10])` (where `10 = 2 * 5` is the product of distinct prime divisors of
`c * (a - b) = -10`). -/
theorem l603_nonunique_counterexample :
    (2 : ℤ) ≡ 4 [ZMOD 2] ∧
    (Int.gcd (2 - 1) (4 - 1) = 1 ∧ Int.gcd (2 - 1) 5 = 1 ∧ Int.gcd (4 - 1) 5 = 1) ∧
    (Int.gcd (2 - 3) (4 - 3) = 1 ∧ Int.gcd (2 - 3) 5 = 1 ∧ Int.gcd (4 - 3) 5 = 1) ∧
    ¬ (1 ≡ 3 [ZMOD 10]) := by
  decide

/-- Counterexample to Section 3.2 parity split (`kesisen.tex:920-921`): `HasCircledast2` does not
prohibit an all-nonzero pair `(m', m'')` with `E' = 2` even entries in `m'` and `E'' = 4` even
entries in `m''` summing to an all-odd `4`-scheme (moreover `m'` is torus-realizable). -/
theorem sec32_parity_circledast2_counterexample :
    let m' := NScheme.scheme4 2 1 1 1 5 2
    let m'' := NScheme.scheme4 (-1) 2 2 2 (-2) 3
    m'.AllNonzero ∧ m''.AllNonzero ∧ HasTriangle m' ∧ HasSquare m' ∧ RealizableOnTorus m' ∧
    HasCircledast2 m' ∧ HasCircledast2 m'' ∧
    (∀ i j : Fin 4, i < j → Odd ((m' + m'') i j)) ∧
    ((Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2 ∧ Even (m' q.1 q.2)).card = 2) ∧
    ((Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2 ∧ Even (m'' q.1 q.2)).card = 4) := by
  let m' := NScheme.scheme4 2 1 1 1 5 2
  let m'' := NScheme.scheme4 (-1) 2 2 2 (-2) 3
  have hreal : RealizableOnTorus m' := by
    let v : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![5, 2], ![2, 1], ![0, 1] ]
    refine realizableOnTorus_of_vectors m' v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
    · fin_cases i
      · exact isPrimitiveVec_of_eq_one 0 rfl
      · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
      · exact isPrimitiveVec_of_eq_one 1 rfl
      · exact isPrimitiveVec_of_eq_one 1 rfl
    · fin_cases i <;> fin_cases j <;> simp_all [v, m']
  have hnz1 : m'.AllNonzero := (m'.allNonzero_def).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [m']
  have hnz2 : m''.AllNonzero := (m''.allNonzero_def).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [m'']
  have pv1 : padicValInt 2 (1 : ℤ) = 0 := padicValInt.one
  have pvn1 : padicValInt 2 (-1 : ℤ) = 0 := by rw [padicValInt_neg_eq]; exact padicValInt.one
  have pv3 : padicValInt 2 (3 : ℤ) = 0 :=
    pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv5 : padicValInt 2 (5 : ℤ) = 0 :=
    pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pv2 : padicValInt 2 (2 : ℤ) = 1 :=
    pvInt_eq (by decide) (by decide) (by decide) (by decide)
  have pvn2 : padicValInt 2 (-2 : ℤ) = 1 := by rw [padicValInt_neg_eq]; exact pv2
  have hc1 : HasCircledast2 m' := by
    rw [hasCircledast2_def]; intro i j k hij hjk
    rw [hasTripleCircledast2_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) |
        simp [m', pv1, pv2, pv5]
  have hc2 : HasCircledast2 m'' := by
    rw [hasCircledast2_def]; intro i j k hij hjk
    rw [hasTripleCircledast2_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) |
        simp [m'', pv2, pvn1, pvn2, pv3]
  refine ⟨hnz1, hnz2, hreal.hasTriangle hnz1, hreal.hasSquare, hreal, hc1, hc2, ?_, ?_, ?_⟩
  · intro i j hij
    rcases (by revert i j hij; decide :
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨
        (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [NScheme.add_apply, NScheme.scheme4_01]; decide
    · simp only [NScheme.add_apply, NScheme.scheme4_02]; decide
    · simp only [NScheme.add_apply, NScheme.scheme4_12]; decide
    · simp only [NScheme.add_apply, NScheme.scheme4_03]; decide
    · simp only [NScheme.add_apply, NScheme.scheme4_13]; decide
    · simp only [NScheme.add_apply, NScheme.scheme4_23]; decide
  · have hS : (Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2 ∧ Even (m' q.1 q.2)) =
        {(0, 1), (2, 3)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      fin_cases a <;> fin_cases b <;> simp [m', Int.even_iff]
    rw [hS]; decide
  · have hS : (Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2 ∧ Even (m'' q.1 q.2)) =
        {(0, 2), (1, 2), (0, 3), (1, 3)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      fin_cases a <;> fin_cases b <;> simp [m'', Int.even_iff]
    rw [hS]; decide

/-- Summary of Section 3.3 numeric and Plücker errata (`kesisen.tex:1042, 1100, 1129-1158`):
`toz ex4 3 = 2` (printed `1`), `toz ex6 3 = 2` (printed `1`), `toz ex8 3 = 3` (printed `5`),
and both `ex7` and `ex8` violate `HasSquare`. -/
theorem sec33_ex4_ex6_ex7_ex8_errata :
    toz ex4 3 = 2 ∧ toz ex6 3 = 2 ∧ toz ex8 3 = 3 ∧
    ¬ HasSquare ex7 ∧ ¬ HasSquare ex8 :=
  ⟨toz_ex4_three, toz_ex6_three, toz_ex8_three, ex7_not_hasSquare, ex8_not_hasSquare⟩

end Papers.arxiv_2508_16323
