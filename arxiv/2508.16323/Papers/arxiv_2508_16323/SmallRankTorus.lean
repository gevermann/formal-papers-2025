module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import Papers.arxiv_2508_16323.PAdicRealization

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
# Exact `(⊛)` Criterion for `N ≤ 4`, Even-`k` Farey Cliques, and `Corollary kolayca`

Establishes Section 2.4 (`N ≤ 4` and even-`k` Farey cliques) and Section 1 (`Theorem torus` for
`2 ≤ N ≤ 4` and `Corollary kolayca`) of `arXiv:2508.16323v1` (`kesisen.tex`) under standard Lean
axioms:

## Main declarations
- `realizableOnTorus_iff_circledast_of_le_four`: sharp `HasCircledast` torus realizability
  criterion for `2 ≤ N ≤ 4`.
- `kFareyGraph_clique_le_two_of_even`, `kFareyGraph_isClique_card_le_two_of_even`: `≤ 2` clique
  bound in `kFareyGraph k` for even `k > 0` (`Remark L639`).
- `kolayca_two`, `kolayca_one`, `kolayca_converse`: all three claims of `Corollary kolayca`
  (`kesisen.tex:216-225, 350-352`) for all `N`.
-/

public section

open TopologicalSpace

namespace Papers.arxiv_2508_16323

private lemma allnz {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero) {i j : Fin N}
    (hij : i < j) : m i j ≠ 0 := (m.allNonzero_def.mp hnz) hij

private lemma pAdicRealizable_of_not_dvd_g123 {N : ℕ} (hN : 3 ≤ N) {m : NScheme N}
    (htri : HasTriangle m) (hsq : HasSquare m) {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ g123 m) : PAdicRealizable m p := by
  rw [g123_eq_of_le m hN] at hnd
  have hnot : ¬ (p : ℤ) ∣ m ⟨0, by omega⟩ ⟨1, by omega⟩ ∨
      ¬ (p : ℤ) ∣ m ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    by_contra h; push Not at h; exact hnd (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h.1 h.2))
  rcases hnot with h1 | h2
  · exact pAdicRealizable_of_exists_unit (by omega) htri hsq hp
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.lt_def], h1⟩
  · exact pAdicRealizable_of_exists_unit (by omega) htri hsq hp
      ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.lt_def], h2⟩

private lemma g123_pos_data {N : ℕ} (hN : 3 ≤ N) {m : NScheme N} (hnz : m.AllNonzero)
    {p : ℕ} (hp : p.Prime) (hdiv : p ∣ g123 m) :
    1 < g123 m ∧ 0 < padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
    0 < padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩) ∧
    nuL p m = min (padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩))
      (padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩)) := by
  have hg_eq := g123_eq_of_le m hN
  have hg0 : g123 m ≠ 0 := by
    rw [hg_eq]; exact Int.gcd_ne_zero_left (allnz hnz (by simp [Fin.lt_def]))
  have hg1 : 1 < g123 m := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hdiv)
  have hdiv_z : (p : ℤ) ∣ (g123 m : ℤ) := Int.natCast_dvd.mpr hdiv; rw [hg_eq] at hdiv_z
  refine ⟨hg1,
    padicValInt_pos_of_dvd hp (allnz hnz (by simp [Fin.lt_def]))
      (hdiv_z.trans (Int.gcd_dvd_left _ _)),
    padicValInt_pos_of_dvd hp (allnz hnz (by simp [Fin.lt_def]))
      (hdiv_z.trans (Int.gcd_dvd_right _ _)),
    nuL_eq_min hN hnz hp⟩

private lemma tozEntry_of_val_zero {N : ℕ} (m : NScheme N) (p : ℕ) {j : Fin N}
    (hj : j.val = 0) : tozEntry m p j = 0 := by rw [tozEntry_def]; split_ifs <;> simp_all

private lemma tozEntry_of_val_one {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m) {j : Fin N} (hj : j.val = 1) :
    tozEntry m p j = 1 := by rw [tozEntry_def, dite_eq_left_of_eq_true (eq_true hc)]; simp [hj]

private lemma tozEntry_of_val_two {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m) {j : Fin N} (hj : j.val = 2) :
    tozEntry m p j =
      if 0 < padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩) ∧
          padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩) =
            padicValInt p (m ⟨1, by omega⟩ ⟨2, by omega⟩) ∧
          padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩) =
            padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩) then 1 else 0 := by
  rw [tozEntry_def, dite_eq_left_of_eq_true (eq_true hc)]; simp [hj]

private lemma tozEntry_of_val_three {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m) {j : Fin N} (hj : j.val = 3) :
    tozEntry m p j =
      if 0 < padicValInt p (m ⟨0, by omega⟩ j) ∧
          padicValInt p (m ⟨0, by omega⟩ j) = padicValInt p (m ⟨1, by omega⟩ j) ∧
          padicValInt p (m ⟨0, by omega⟩ j) = padicValInt p (m ⟨2, by omega⟩ j) ∧
          padicValInt p (m ⟨0, by omega⟩ j) ≤ nuL p m then
        (p : ℚ) ^ ((padicValInt p (m ⟨0, by omega⟩ j) : ℤ) - (nuL p m : ℤ))
      else 0 := by
  rw [tozEntry_def, dite_eq_left_of_eq_true (eq_true hc)]; simp [hj]

private lemma toz_four_eq (m : NScheme 4) (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ g123 m) :
    (p.Prime ∧ 3 ≤ 4 ∧ 1 < g123 m ∧ p ∣ g123 m) ∧
    0 < padicValInt p (m 0 1) ∧ 0 < padicValInt p (m 0 2) ∧
    nuL p m = min (padicValInt p (m 0 1)) (padicValInt p (m 0 2)) ∧
    tozEntry m p 2 = (if padicValInt p (m 0 2) = padicValInt p (m 1 2) ∧
        padicValInt p (m 0 2) = padicValInt p (m 0 1) then 1 else 0) ∧
    toz m p = 1 + tozEntry m p 2 + tozEntry m p 3 := by
  obtain ⟨hg1, h01, h02, hnuL⟩ := g123_pos_data (by decide) hnz hp hdiv
  change 0 < padicValInt p (m 0 1) at h01; change 0 < padicValInt p (m 0 2) at h02
  change nuL p m = min (padicValInt p (m 0 1)) (padicValInt p (m 0 2)) at hnuL
  have hc : p.Prime ∧ 3 ≤ 4 ∧ 1 < g123 m ∧ p ∣ g123 m := ⟨hp, by decide, hg1, hdiv⟩
  refine ⟨hc, h01, h02, hnuL, ?_, ?_⟩
  · rw [tozEntry_of_val_two m hc rfl]
    change (if 0 < padicValInt p (m 0 2) ∧ _ then 1 else 0) = _
    simp only [h02, true_and]; rfl
  · rw [toz_def, Fin.sum_univ_four, tozEntry_of_val_zero m p rfl,
      tozEntry_of_val_one m hc rfl, zero_add, add_assoc]

private lemma card_three_insert_ne {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  refine ⟨fun hba ↦ ?_, fun hca ↦ ?_, fun hbc ↦ ?_⟩ <;>
    · first
        | rw [show ({a, b, c} : Finset α) = {a, c} by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton, hba]; tauto] at h
        | rw [show ({a, b, c} : Finset α) = {a, b} by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton, hca]; tauto] at h
        | rw [show ({a, b, c} : Finset α) = {a, c} by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton, hbc]; tauto] at h
      exact absurd h (Finset.card_le_two.trans_lt (by decide)).ne

private lemma dvd_pow_succ_of_det_zmod {N p c : ℕ} (hp : p ≠ 0) {m : NScheme N}
    {v : Fin N → ZMod (p ^ (c + 1)) × ZMod (p ^ (c + 1))} {z0 j k : Fin N}
    (hz0 : v z0 = (1, 0))
    (hdet : ∀ a b : Fin N, (v a).1 * (v b).2 - (v a).2 * (v b).1 = (m a b : ZMod (p ^ (c + 1))))
    {uj uk : ℤ} (huj : m z0 j = (p : ℤ) ^ c * uj) (huk : m z0 k = (p : ℤ) ^ c * uk)
    (hdvd : (p : ℤ) ∣ ((v j).1.val : ℤ) * uk - uj * ((v k).1.val : ℤ)) :
    (p : ℤ) ^ (c + 1) ∣ m j k := by
  have : NeZero (p ^ (c + 1)) := ⟨pow_ne_zero _ hp⟩
  have hdetjk := hdet j k
  rw [vec_snd_eq_of_fst_one hz0 (hdet z0 j), vec_snd_eq_of_fst_one hz0 (hdet z0 k)] at hdetjk
  have hsub : ((p ^ (c + 1) : ℕ) : ℤ) ∣
      (m j k - (((v j).1.val : ℤ) * m z0 k - m z0 j * ((v k).1.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hdetjk, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hrhs : ((p ^ (c + 1) : ℕ) : ℤ) ∣
      (((v j).1.val : ℤ) * m z0 k - m z0 j * ((v k).1.val : ℤ)) :=
    ⟨q, by
      calc ((v j).1.val : ℤ) * m z0 k - m z0 j * ((v k).1.val : ℤ)
          = (p : ℤ) ^ c * (((v j).1.val : ℤ) * uk - uj * ((v k).1.val : ℤ)) := by
              rw [huj, huk]; ring
        _ = ((p ^ (c + 1) : ℕ) : ℤ) * q := by rw [hq, pow_succ]; push_cast; ring⟩
  rw [show (p : ℤ) ^ (c + 1) = ((p ^ (c + 1) : ℕ) : ℤ) by push_cast; rfl]
  simpa using dvd_add hsub hrhs

private lemma zmod2_eq_one_of_not_dvd {z : ℤ} (h : ¬ (2 : ℤ) ∣ z) : (z : ZMod 2) = 1 := by
  have h0 : (z : ZMod 2) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp h
  have hlt : (z : ZMod 2).val < 2 := ZMod.val_lt _
  have hv : (z : ZMod 2).val ≠ 0 := fun hv0 ↦
    h0 (by rw [← ZMod.natCast_zmod_val (z : ZMod 2), hv0]; rfl)
  rw [← ZMod.natCast_zmod_val (z : ZMod 2), show (z : ZMod 2).val = 1 by omega]; rfl

private lemma zmod2_natCast_eq_one {n : ℕ} (h : ¬ 2 ∣ n) : (n : ZMod 2) = 1 := by
  simpa only [Int.cast_natCast] using zmod2_eq_one_of_not_dvd (mt Int.ofNat_dvd.mp h)

private lemma not_pAdicRealizable_two_of_triple_eq {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero)
    {i j k : Fin N} (hij : i < j) (hik : i < k) (hjk : j < k)
    (hpos : 0 < padicValInt 2 (m i j))
    (heq1 : padicValInt 2 (m i j) = padicValInt 2 (m i k))
    (heq2 : padicValInt 2 (m i j) = padicValInt 2 (m j k)) :
    ¬ PAdicRealizable m 2 := fun hm2 ↦ by
  let c := padicValInt 2 (m i j)
  obtain ⟨v, hvi, hprim, hdet⟩ :=
    exists_normalized_pAdic_vectors Nat.prime_two (by omega : 1 ≤ c + 1) hm2 i
  have hodd_prod : ∀ z : ℤ, z ≠ 0 → padicValInt 2 z = c →
      ∃ u : ℤ, z = (2 : ℤ) ^ c * u ∧ ¬ (2 : ℤ) ∣ u := fun z hzne hzc ↦ by
    obtain ⟨u, hu⟩ := hzc ▸ (padicValInt_dvd z : ((2 : ℕ) : ℤ) ^ padicValInt 2 z ∣ z)
    refine ⟨u, hu, fun ⟨q, hq⟩ ↦ ?_⟩
    have hle := ((padicValInt_dvd_iff_of_ne_one Nat.prime_two.ne_one (c + 1) z).mp
      ⟨q, by rw [hu, hq, pow_succ]; ring⟩).resolve_left hzne
    omega
  obtain ⟨uij, huij, huij_odd⟩ := hodd_prod (m i j) (allnz hnz hij) rfl
  obtain ⟨uik, huik, huik_odd⟩ := hodd_prod (m i k) (allnz hnz hik) heq1.symm
  have hv_odd : ∀ a : Fin N, (2 : ℤ) ^ c ∣ m i a → ¬ 2 ∣ (v a).1.val := fun a h2ca hd ↦
    hprim a ⟨hd, dvd_snd_val_of_dvd Nat.prime_two (by omega) hvi (hdet i a)
      ((pow_dvd_pow (2 : ℤ) hpos).trans (by simpa using h2ca))⟩
  have heven_diff : ((2 : ℕ) : ℤ) ∣
      ((v j).1.val : ℤ) * uik - uij * ((v k).1.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [zmod2_natCast_eq_one (hv_odd j ⟨uij, huij⟩),
      zmod2_natCast_eq_one (hv_odd k ⟨uik, huik⟩),
      zmod2_eq_one_of_not_dvd huij_odd, zmod2_eq_one_of_not_dvd huik_odd]; ring
  have hdvd_c1 := dvd_pow_succ_of_det_zmod Nat.prime_two.ne_zero hvi hdet huij huik heven_diff
  have hle := ((padicValInt_dvd_iff_of_ne_one Nat.prime_two.ne_one (c + 1) (m j k)).mp
    (by simpa using hdvd_c1)).resolve_left (allnz hnz hjk)
  omega

private lemma not_pAdicRealizable_of_const_padicValInt {N : ℕ} {m : NScheme N}
    (hnz : m.AllNonzero) {p c : ℕ} (hp : p.Prime) (hpN : p < N) (hc : 0 < c)
    (hconst : ∀ i j : Fin N, i < j → padicValInt p (m i j) = c) :
    ¬ PAdicRealizable m p := fun hmp ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  have := hp.two_le; have hN1 : 1 ≤ N := by omega
  let z0 : Fin N := ⟨0, hN1⟩
  obtain ⟨v, hv0, hprim, hdet⟩ := exists_normalized_pAdic_vectors hp (by omega : 1 ≤ c + 1) hmp z0
  have hpc_all := dvd_pow_perm_of_le m 1 fun i j hij ↦ (hconst i j hij).ge
  simp only [NScheme.perm_one] at hpc_all
  let u := scaleDivScheme m ((p : ℤ) ^ c) hpc_all
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ 1 ≤ j.val
  let T : Finset (ZMod p) := Finset.univ.erase 0
  have hu_u : ∀ j ∈ S, IsUnit (u z0 j : ZMod p) := fun j hj ↦ by
    have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    have h0j : z0 < j := by simp only [Fin.lt_def, z0]; omega
    exact (zmod_prime_isUnit_iff hp _).mpr
      (scaleDivScheme_not_dvd_of_eq hnz hp hpc_all h0j.ne (hconst z0 j h0j))
  have hf_mem : ∀ j ∈ S, ((v j).1.val : ZMod p) * (u z0 j : ZMod p)⁻¹ ∈ T := fun j hj ↦ by
    have hinv_u : IsUnit (u z0 j : ZMod p)⁻¹ :=
      IsUnit.of_mul_eq_one (u z0 j : ZMod p) (by rw [mul_comm, ZMod.mul_inv_of_unit _ (hu_u j hj)])
    have hp_v2 := dvd_snd_val_of_dvd hp (by omega) hv0 (hdet z0 j)
      (by simpa using (pow_dvd_pow (p : ℤ) hc).trans (hpc_all z0 j))
    have hvj1_ndvd : ¬ p ∣ (v j).1.val := fun hd ↦ hprim j ⟨hd, hp_v2⟩
    have hvj1_unit : IsUnit ((v j).1.val : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr hvj1_ndvd
    exact Finset.mem_erase.mpr
      ⟨zmod_ne_zero_of_isUnit hp (hvj1_unit.mul hinv_u), Finset.mem_univ _⟩
  have hcard_S : S.card = N - 1 := by
    have hsub : S = Finset.univ.erase z0 := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, z0, and_true]; omega
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcard_T : T.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  obtain ⟨j, hjS, k, hkS, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [hcard_T, hcard_S]; omega : T.card < S.card) hf_mem
  have hmodp : ((v j).1.val : ZMod p) * (u z0 k : ZMod p) -
      (u z0 j : ZMod p) * ((v k).1.val : ZMod p) = 0 := by
    have h0j := ZMod.mul_inv_of_unit _ (hu_u j hjS)
    have h0k := ZMod.mul_inv_of_unit _ (hu_u k hkS)
    linear_combination (u z0 j : ZMod p) * (u z0 k : ZMod p) * (sub_eq_zero.mpr heq) -
      ((v j).1.val : ZMod p) * (u z0 k : ZMod p) * h0j +
      ((v k).1.val : ZMod p) * (u z0 j : ZMod p) * h0k
  have hp_div : (p : ℤ) ∣ (((v j).1.val : ℤ) * u z0 k - u z0 j * ((v k).1.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hmodp
  have hdvd_c1 := dvd_pow_succ_of_det_zmod hp.ne_zero hv0 hdet
    (scaleDivScheme_mul m ((p : ℤ) ^ c) hpc_all z0 j).symm
    (scaleDivScheme_mul m ((p : ℤ) ^ c) hpc_all z0 k).symm hp_div
  have hle := ((padicValInt_dvd_iff_of_ne_one hp.ne_one (c + 1) (m j k)).mp hdvd_c1).resolve_left
    (m.allNonzero_ne hnz hne)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hconst j k hlt] at hle; omega
  · rw [m.skew k j, padicValInt_neg_eq, hconst k j hgt] at hle; omega

private lemma pAdicRealizable_four_of_lt_nuL_entry {m : NScheme 4} (htri : HasTriangle m)
    (hsq : HasSquare m) (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime)
    (hex : ∃ i j : Fin 4, i < j ∧ padicValInt p (m i j) < nuL p m) :
    PAdicRealizable m p := by
  have hnuL := nuL_eq_min (by decide) hnz hp
  change nuL p m = min (padicValInt p (m 0 1)) (padicValInt p (m 0 2)) at hnuL
  have ht012 := triangle_padicValInt htri hnz hp (by decide : (0 : Fin 4) ≠ 1)
    (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)
  obtain ⟨i₀, j₀, hij, hd_le⟩ := exists_min_upper_entry (by decide) m p
  let d := padicValInt p (m i₀ j₀)
  have hd_lt : d < nuL p m := by obtain ⟨i, j, h, hlt⟩ := hex; exact (hd_le i j h).trans_lt hlt
  have h01' : d < padicValInt p (m 0 1) := by rw [hnuL] at hd_lt; omega
  have h02' : d < padicValInt p (m 0 2) := by rw [hnuL] at hd_lt; omega
  have h12' : d < padicValInt p (m 1 2) := by rw [hnuL] at hd_lt; omega
  have hi₀ : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by fin_cases i₀ <;> simp
  have hj₀ : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 := by fin_cases j₀ <;> simp
  have hall_le_nu : ∀ i : Fin 3, padicValInt p (m ⟨i.val, by omega⟩ 3) ≤ nuL p m := by
    by_contra hgt_nu; push Not at hgt_nu; obtain ⟨i', hi'⟩ := hgt_nu
    have hnu_eq := (alldiv_le (by decide) htri hnz hp (j := (3 : Fin 4)) (by decide)).1 ⟨i', hi'⟩
    have hd_in3 : ∃ i'' : Fin 3, padicValInt p (m ⟨i''.val, by omega⟩ 3) = d := by
      rcases hi₀ with rfl | rfl | rfl | rfl <;> rcases hj₀ with rfl | rfl | rfl | rfl <;>
        dsimp only [d] at h01' h02' h12' ⊢ <;>
        first | exact absurd hij (by decide) | omega | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ |
          exact ⟨2, rfl⟩
    obtain ⟨i'', hi''⟩ := hd_in3
    have hle_j : nuJ p m 3 ≤ padicValInt p (m ⟨i''.val, by omega⟩ 3) := by
      rw [nuJ_eq_min_ge_three (by decide) m p (by decide)]
      fin_cases i'' <;> [change _ ≤ padicValInt p (m ⟨0, by omega⟩ 3);
        change _ ≤ padicValInt p (m ⟨1, by omega⟩ 3);
        change _ ≤ padicValInt p (m ⟨2, by omega⟩ 3)] <;> omega
    omega
  have heq3 := (alldiv_le (by decide) htri hnz hp (j := (3 : Fin 4)) (by decide)).2 hall_le_nu
  have hd_eq : padicValInt p (m 0 3) = d := by
    have e0 := heq3.2 0; have e1 := heq3.2 1; have e2 := heq3.2 2
    change padicValInt p (m 0 3) = nuJ p m 3 at e0
    change padicValInt p (m 1 3) = nuJ p m 3 at e1
    change padicValInt p (m 2 3) = nuJ p m 3 at e2
    rcases hi₀ with rfl | rfl | rfl | rfl <;> rcases hj₀ with rfl | rfl | rfl | rfl <;>
      dsimp only [d] at h01' h02' h12' ⊢ <;> first | exact absurd hij (by decide) | omega
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3; have hd_all := dvd_pow_perm_of_le m σ hd_le
  let u := scaleDivScheme (m.perm σ) ((p : ℤ) ^ d) hd_all
  have hu01 : ¬ (p : ℤ) ∣ u 0 1 := by
    apply scaleDivScheme_not_dvd_of_eq (hnz.perm σ) hp hd_all (by decide)
    rw [NScheme.perm_apply]; dsimp only [σ]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left]; exact hd_eq
  have hd_02 : (p : ℤ) ∣ u 0 2 := by
    apply scaleDivScheme_dvd_of_lt hp hd_all; rw [NScheme.perm_apply]; dsimp only [σ]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h02'
  have hd_03 : (p : ℤ) ∣ u 0 3 := by
    apply scaleDivScheme_dvd_of_lt hp hd_all; rw [NScheme.perm_apply]; dsimp only [σ]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_right]; exact h01'
  have hcard := forbSet_card_lt_of_dvd (by decide) u hp fun j hj ↦ by
    left; change (p : ℤ) ∣ u 0 j
    fin_cases j <;> first | exact absurd hj (by decide) | exact hd_02 | exact hd_03
  exact pAdicRealizable_of_perm_forbSet (by decide) htri hsq hp σ hd_all hu01 hcard

private lemma exists_perm_nuL_zero_one {N : ℕ} (hN : 3 ≤ N) {m : NScheme N} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime)
    (hge : ∀ i j : Fin N, i < j → nuL p m ≤ padicValInt p (m i j)) :
    ∃ σ : Equiv.Perm (Fin N),
      padicValInt p (m.perm σ ⟨0, by omega⟩ ⟨1, by omega⟩) = nuL p m ∧
      (∀ a b : Fin N, (p : ℤ) ^ nuL p m ∣ m.perm σ a b) ∧
      ((padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩) =
          padicValInt p (m ⟨1, by omega⟩ ⟨2, by omega⟩) ∧
        padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩) =
          padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩)) ↔
       (padicValInt p (m.perm σ ⟨0, by omega⟩ ⟨2, by omega⟩) =
          padicValInt p (m.perm σ ⟨1, by omega⟩ ⟨2, by omega⟩) ∧
        padicValInt p (m.perm σ ⟨0, by omega⟩ ⟨2, by omega⟩) =
          padicValInt p (m.perm σ ⟨0, by omega⟩ ⟨1, by omega⟩))) ∧
      (∀ k : Fin N, 3 ≤ k.val →
        ((padicValInt p (m ⟨0, by omega⟩ k) = nuL p m ∧
          padicValInt p (m ⟨1, by omega⟩ k) = nuL p m ∧
          padicValInt p (m ⟨2, by omega⟩ k) = nuL p m) ↔
         (padicValInt p (m.perm σ ⟨0, by omega⟩ k) = nuL p m ∧
          padicValInt p (m.perm σ ⟨1, by omega⟩ k) = nuL p m ∧
          padicValInt p (m.perm σ ⟨2, by omega⟩ k) = nuL p m))) := by
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩; let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  have hnuL : nuL p m = min (padicValInt p (m i0 i1)) (padicValInt p (m i0 i2)) :=
    nuL_eq_min hN hnz hp
  have ht012 := triangle_padicValInt htri hnz hp h01 h02 h12
  by_cases h01_eq : padicValInt p (m i0 i1) = nuL p m
  · exact ⟨1, by simpa using h01_eq,
      by simpa only [NScheme.perm_one] using dvd_pow_perm_of_le m 1 hge,
      by simp only [NScheme.perm_one], fun _ _ ↦ by simp only [NScheme.perm_one]⟩
  · have h12_eq : padicValInt p (m i1 i2) = nuL p m := by rw [hnuL] at h01_eq ⊢; omega
    let σ : Equiv.Perm (Fin N) := Equiv.swap i0 i2
    have hσ0 : σ ⟨0, by omega⟩ = i2 := Equiv.swap_apply_left i0 i2
    have hσ1 : σ ⟨1, by omega⟩ = i1 := Equiv.swap_apply_of_ne_of_ne h01.symm h12
    have hσ2 : σ ⟨2, by omega⟩ = i0 := Equiv.swap_apply_right i0 i2
    refine ⟨σ, ?_, dvd_pow_perm_of_le m σ hge, ?_, fun k hk ↦ ?_⟩
    · rw [NScheme.perm_apply, hσ0, hσ1, m.skew i1 i2, padicValInt_neg_eq, h12_eq]
    · simp only [NScheme.perm_apply, hσ0, hσ1, hσ2, m.skew i0 i2, m.skew i0 i1, m.skew i1 i2,
        padicValInt_neg_eq]
      change (padicValInt p (m i0 i2) = padicValInt p (m i1 i2) ∧
        padicValInt p (m i0 i2) = padicValInt p (m i0 i1)) ↔ _
      tauto
    · have hσk : σ k = k := Equiv.swap_apply_of_ne_of_ne
        (fun e ↦ by have := congrArg Fin.val e; simp [i0] at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; simp [i2] at this; omega)
      simp only [NScheme.perm_apply, hσ0, hσ1, hσ2, hσk]
      change (padicValInt p (m i0 k) = nuL p m ∧ padicValInt p (m i1 k) = nuL p m ∧
        padicValInt p (m i2 k) = nuL p m) ↔ _
      tauto

private lemma not_both_dvd_of_hasTriangle {N : ℕ} (hN : 3 ≤ N) {u : NScheme N}
    (hutri : HasTriangle u) {p : ℕ} (hu01 : ¬ (p : ℤ) ∣ u ⟨0, by omega⟩ ⟨1, by omega⟩) :
    ¬ ((p : ℤ) ∣ u ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
      (p : ℤ) ∣ u ⟨1, by omega⟩ ⟨2, by omega⟩) := fun ⟨h02, h12⟩ ↦ by
  have hdiv_gcd : (p : ℤ) ∣ (Int.gcd (u ⟨0, by omega⟩ ⟨2, by omega⟩)
      (u ⟨1, by omega⟩ ⟨2, by omega⟩) : ℤ) := Int.dvd_coe_gcd h02 h12
  rw [← ((hasTriangle_iff_all u).mp hutri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).2]
    at hdiv_gcd
  exact hu01 (hdiv_gcd.trans (Int.gcd_dvd_left _ _))

private lemma pAdicRealizable_two_iff_toz_lt_of_three {m : NScheme 3} (htri : HasTriangle m)
    (hnz : m.AllNonzero) : PAdicRealizable m 2 ↔ toz m 2 < (2 : ℚ) := by
  have hsq : HasSquare m := (hasSquare_def m).mpr fun i j k l hij hjk hkl ↦ by exfalso; omega
  by_cases hdiv2 : 2 ∣ g123 m
  · obtain ⟨hg1, h01, h02, hnuL⟩ := g123_pos_data (by decide) hnz Nat.prime_two hdiv2
    change 0 < padicValInt 2 (m 0 1) at h01; change 0 < padicValInt 2 (m 0 2) at h02
    change nuL 2 m = min (padicValInt 2 (m 0 1)) (padicValInt 2 (m 0 2)) at hnuL
    have hcond : Nat.Prime 2 ∧ 3 ≤ 3 ∧ 1 < g123 m ∧ 2 ∣ g123 m :=
      ⟨Nat.prime_two, le_rfl, hg1, hdiv2⟩
    have htoz : toz m 2 = (1 : ℚ) +
        if padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
            padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1) then 1 else 0 := by
      rw [toz_def, Fin.sum_univ_three, tozEntry_of_val_zero m 2 rfl,
        tozEntry_of_val_one m hcond rfl, tozEntry_of_val_two m hcond rfl, zero_add]
      change 1 + (if 0 < padicValInt 2 (m 0 2) ∧ _ then 1 else 0) = _
      simp only [h02, true_and]; rfl
    constructor
    · intro hm2; by_contra hge; rw [htoz] at hge
      have heq : padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
          padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1) := by
        by_contra hn; simp [hn] at hge
      exact not_pAdicRealizable_two_of_triple_eq hnz (by decide : (0 : Fin 3) < 1)
        (by decide : (0 : Fin 3) < 2) (by decide : (1 : Fin 3) < 2) h01 heq.2.symm
        (heq.2.symm.trans heq.1) hm2
    · intro hlt; rw [htoz] at hlt
      have hneq : ¬ (padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
          padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1)) := fun heq ↦ by
        simp only [eq_true heq, ↓reduceIte] at hlt; norm_num at hlt
      have ht012 := triangle_padicValInt htri hnz Nat.prime_two
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      have hge : ∀ a b : Fin 3, a < b → nuL 2 m ≤ padicValInt 2 (m a b) := fun a b hab ↦ by
        have h01' : nuL 2 m ≤ padicValInt 2 (m 0 1) := by rw [hnuL]; omega
        have h02' : nuL 2 m ≤ padicValInt 2 (m 0 2) := by rw [hnuL]; omega
        have h12' : nuL 2 m ≤ padicValInt 2 (m 1 2) := by rw [hnuL]; omega
        have ha : a.val < 3 := a.isLt; have hb : b.val < 3 := b.isLt
        have hlt : a.val < b.val := hab
        rcases (by simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; omega :
          (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      obtain ⟨σ, hu01_val, hc_all, hiff123, _⟩ :=
        exists_perm_nuL_zero_one (by decide) htri hnz Nat.prime_two hge
      let u := scaleDivScheme (m.perm σ) ((2 : ℤ) ^ nuL 2 m) hc_all
      have hu01 : ¬ (2 : ℤ) ∣ u 0 1 :=
        scaleDivScheme_not_dvd_of_eq (hnz.perm σ) Nat.prime_two hc_all (by decide) hu01_val
      have h12_or : (2 : ℤ) ∣ u 0 2 ∨ (2 : ℤ) ∣ u 1 2 := by
        by_contra hnot; push Not at hnot
        have e02 := padicValInt_eq_of_not_dvd_scaled (hnz.perm σ) Nat.prime_two hc_all
          (by decide : (0 : Fin 3) < 2) hnot.1
        have e12 := padicValInt_eq_of_not_dvd_scaled (hnz.perm σ) Nat.prime_two hc_all
          (by decide : (1 : Fin 3) < 2) hnot.2
        exact hneq (hiff123.mpr ⟨e02.trans e12.symm, e02.trans hu01_val.symm⟩)
      have hcard := forbSet_card_lt_of_dvd (by decide) u Nat.prime_two fun j hj ↦ by
        obtain rfl : j = 2 := by ext; have := j.isLt; omega
        exact h12_or
      exact pAdicRealizable_of_perm_forbSet (by decide) htri hsq Nat.prime_two σ hc_all hu01 hcard
  · exact ⟨fun _ ↦ by rw [toz_eq_zero_of_not m (by tauto)]; norm_num,
      fun _ ↦ pAdicRealizable_of_not_dvd_g123 (by decide) htri hsq Nat.prime_two hdiv2⟩

private lemma pAdicRealizable_two_iff_toz_lt_of_four {m : NScheme 4} (htri : HasTriangle m)
    (hsq : HasSquare m) (hnz : m.AllNonzero) : PAdicRealizable m 2 ↔ toz m 2 < (2 : ℚ) := by
  by_cases hdiv2 : 2 ∣ g123 m
  · obtain ⟨hcond, h01, h02, hnuL, he2_eq, htoz⟩ := toz_four_eq m hnz Nat.prime_two hdiv2
    have he3_eq := tozEntry_of_val_three m hcond (j := (3 : Fin 4)) rfl
    constructor
    · intro hm2
      have he2 : tozEntry m 2 2 = 0 := by
        rw [he2_eq]; split_ifs with heq
        · exact absurd hm2 (not_pAdicRealizable_two_of_triple_eq hnz (by decide : (0 : Fin 4) < 1)
            (by decide : (0 : Fin 4) < 2) (by decide : (1 : Fin 4) < 2) h01 heq.2.symm
            (heq.2.symm.trans heq.1))
        · rfl
      have he3 : tozEntry m 2 3 < 1 := by
        rw [he3_eq]; split_ifs with h3
        · have hlt : padicValInt 2 (m 0 3) < nuL 2 m := lt_of_le_of_ne h3.2.2.2 fun heq_nu ↦ by
            rcases (by rw [hnuL]; omega : padicValInt 2 (m 0 1) = nuL 2 m ∨
                padicValInt 2 (m 0 2) = nuL 2 m) with h_1 | h_2
            · exact not_pAdicRealizable_two_of_triple_eq hnz (by decide : (0 : Fin 4) < 1)
                (by decide : (0 : Fin 4) < 3) (by decide : (1 : Fin 4) < 3)
                (h_1 ▸ h01) (h_1.trans heq_nu.symm) (h_1.trans (heq_nu.symm.trans h3.2.1)) hm2
            · exact not_pAdicRealizable_two_of_triple_eq hnz (by decide : (0 : Fin 4) < 2)
                (by decide : (0 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3)
                (h_2 ▸ h02) (h_2.trans heq_nu.symm) (h_2.trans (heq_nu.symm.trans h3.2.2.1)) hm2
          exact zpow_lt_one_of_neg₀ (by norm_num) (by omega :
            (padicValInt 2 (m 0 3) : ℤ) - (nuL 2 m : ℤ) < 0)
        · norm_num
      linarith [htoz, he2, he3]
    · intro hlt
      have he3_nn := tozEntry_nonneg m 2 3
      have hnot123 : ¬ (padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
          padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1)) := fun heq ↦ by
        rw [htoz, he2_eq] at hlt; simp only [eq_true heq, ↓reduceIte] at hlt; linarith
      have he2_eq0 : tozEntry m 2 2 = 0 := by rw [he2_eq]; simp [hnot123]
      have hnot03nu : ¬ (0 < padicValInt 2 (m 0 3) ∧
          padicValInt 2 (m 0 3) = padicValInt 2 (m 1 3) ∧
          padicValInt 2 (m 0 3) = padicValInt 2 (m 2 3) ∧
          padicValInt 2 (m 0 3) = nuL 2 m) := fun ⟨ha, hb, hc, hd⟩ ↦ by
        have he3_1 : tozEntry m 2 3 = 1 := by
          rw [he3_eq]; split_ifs with h
          · change (2 : ℚ) ^ ((padicValInt 2 (m 0 3) : ℤ) - (nuL 2 m : ℤ)) = 1
            rw [hd, sub_self, zpow_zero]
          · exact absurd ⟨ha, hb, hc, hd.le⟩ h
        linarith [htoz, he2_eq0, he3_1]
      by_cases hlt_nu : ∃ i j : Fin 4, i < j ∧ padicValInt 2 (m i j) < nuL 2 m
      · exact pAdicRealizable_four_of_lt_nuL_entry htri hsq hnz Nat.prime_two hlt_nu
      · push Not at hlt_nu
        obtain ⟨σ, hu01_val, hc_all, hiff123, hiff03⟩ :=
          exists_perm_nuL_zero_one (by decide) htri hnz Nat.prime_two hlt_nu
        let u := scaleDivScheme (m.perm σ) ((2 : ℤ) ^ nuL 2 m) hc_all
        have hu01 : ¬ (2 : ℤ) ∣ u 0 1 :=
          scaleDivScheme_not_dvd_of_eq (hnz.perm σ) Nat.prime_two hc_all (by decide) hu01_val
        have h12_or : (2 : ℤ) ∣ u 0 2 ∨ (2 : ℤ) ∣ u 1 2 := by
          by_contra hnot; push Not at hnot
          have e02 := padicValInt_eq_of_not_dvd_scaled (hnz.perm σ) Nat.prime_two hc_all
            (by decide : (0 : Fin 4) < 2) hnot.1
          have e12 := padicValInt_eq_of_not_dvd_scaled (hnz.perm σ) Nat.prime_two hc_all
            (by decide : (1 : Fin 4) < 2) hnot.2
          exact hnot123 (hiff123.mpr ⟨e02.trans e12.symm, e02.trans hu01_val.symm⟩)
        have h12_nb := not_both_dvd_of_hasTriangle (by decide)
          (scaleDivScheme_hasTriangle (htri.perm σ) (pow_ne_zero _ (by decide)) hc_all) hu01
        have h03_or : (2 : ℤ) ∣ u 0 3 ∨ (2 : ℤ) ∣ u 1 3 := by
          by_contra hnot; push Not at hnot
          have hpl := (hasSquare_def _).mp
            (scaleDivScheme_hasSquare (hsq.perm σ) (pow_ne_zero _ (by decide)) hc_all)
            0 1 2 3 (by decide) (by decide) (by decide)
          rw [pluckerQuad_def] at hpl
          have h23' : ¬ (2 : ℤ) ∣ u 2 3 := fun h23d ↦ by
            have hd23 : (2 : ℤ) ∣ u 0 1 * u 2 3 := dvd_mul_of_dvd_right h23d _
            rcases h12_or with h02d | h12d
            · have hdiv : (2 : ℤ) ∣ u 0 3 * u 1 2 := by
                rw [show u 0 3 * u 1 2 = u 0 2 * u 1 3 - u 0 1 * u 2 3 by linear_combination hpl]
                exact dvd_sub (dvd_mul_of_dvd_left h02d _) hd23
              exact hnot.1 ((Int.Prime.dvd_mul' Nat.prime_two hdiv).resolve_right
                (fun h ↦ h12_nb ⟨h02d, h⟩))
            · have hdiv : (2 : ℤ) ∣ u 0 2 * u 1 3 := by
                rw [show u 0 2 * u 1 3 = u 0 1 * u 2 3 + u 0 3 * u 1 2 by linear_combination -hpl]
                exact dvd_add hd23 (dvd_mul_of_dvd_right h12d _)
              exact hnot.2 ((Int.Prime.dvd_mul' Nat.prime_two hdiv).resolve_left
                (fun h ↦ h12_nb ⟨h, h12d⟩))
          have ev : ∀ a b : Fin 4, a < b → ¬ (2 : ℤ) ∣ u a b →
              padicValInt 2 (m.perm σ a b) = nuL 2 m := fun a b hab hnd ↦
            padicValInt_eq_of_not_dvd_scaled (hnz.perm σ) Nat.prime_two hc_all hab hnd
          have h03' := (hiff03 3 (by decide)).mpr ⟨ev 0 3 (by decide) hnot.1,
            ev 1 3 (by decide) hnot.2, ev 2 3 (by decide) h23'⟩
          have hc_pos : 0 < nuL 2 m := by rw [hnuL]; exact lt_min h01 h02
          exact hnot03nu ⟨hc_pos.trans_eq h03'.1.symm, h03'.1.trans h03'.2.1.symm,
            h03'.1.trans h03'.2.2.symm, h03'.1⟩
        have hcard := forbSet_card_lt_of_dvd (by decide) u Nat.prime_two fun j hj ↦ by
          change (2 : ℤ) ∣ u 0 j ∨ (2 : ℤ) ∣ u 1 j
          rcases (by have := j.isLt; simp only [Fin.ext_iff, Fin.val_two,
              show ((3 : Fin 4).val) = 3 from rfl]; omega : j = 2 ∨ j = 3) with rfl | rfl
          · exact h12_or
          · exact h03_or
        exact pAdicRealizable_of_perm_forbSet (by decide) htri hsq Nat.prime_two σ hc_all hu01 hcard
  · exact ⟨fun _ ↦ by rw [toz_eq_zero_of_not m (by tauto)]; norm_num,
      fun _ ↦ pAdicRealizable_of_not_dvd_g123 (by decide) htri hsq Nat.prime_two hdiv2⟩

private lemma fin4_lt_cases {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) (h03 : P 0 3) (h13 : P 1 3) (h23 : P 2 3)
    {a b : Fin 4} (hab : a < b) : P a b := by
  have ha : a.val < 4 := a.isLt; have hb : b.val < 4 := b.isLt; have hlt : a.val < b.val := hab
  have hc : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
      (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4).val) = 3 from rfl]; omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    assumption

private lemma pAdicRealizable_three_iff_toz_lt_of_four {m : NScheme 4} (htri : HasTriangle m)
    (hsq : HasSquare m) (hnz : m.AllNonzero) : PAdicRealizable m 3 ↔ toz m 3 < (3 : ℚ) := by
  have hp3 : Nat.Prime 3 := by decide
  by_cases hdiv3 : 3 ∣ g123 m
  · obtain ⟨hcond, h01, h02, hnuL, he2_eq, htoz⟩ := toz_four_eq m hnz hp3 hdiv3
    have hconst_iff : toz m 3 = 3 ↔
        ∃ c : ℕ, 0 < c ∧ ∀ i j : Fin 4, i < j → padicValInt 3 (m i j) = c := by
      have he2_le := tozEntry_le_one m hp3 2; have he3_le := tozEntry_le_one m hp3 3
      constructor
      · intro h3; have he2 : tozEntry m 3 2 = 1 := by linarith
        have he3 : tozEntry m 3 3 = 1 := by linarith
        have h123 : padicValInt 3 (m 0 2) = padicValInt 3 (m 1 2) ∧
            padicValInt 3 (m 0 2) = padicValInt 3 (m 0 1) := by
          rw [he2_eq] at he2; split_ifs at he2 with h
          · exact h
          · norm_num at he2
        have h03_cond : 0 < padicValInt 3 (m 0 3) ∧ padicValInt 3 (m 0 3) = padicValInt 3 (m 1 3) ∧
            padicValInt 3 (m 0 3) = padicValInt 3 (m 2 3) ∧
            padicValInt 3 (m 0 3) = nuL 3 m := by
          rw [tozEntry_of_val_three m hcond rfl] at he3; split_ifs at he3 with h
          · change (3 : ℚ) ^ ((padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ)) = 1 at he3
            have hle3 : padicValInt 3 (m 0 3) ≤ nuL 3 m := h.2.2.2
            have hge : 0 ≤ (padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ) := by
              by_contra hlt
              have h1 := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 3)
                (by omega : (padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ) < 0)
              rw [he3] at h1; norm_num at h1
            exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
          · norm_num at he3
        refine ⟨nuL 3 m, by rw [hnuL]; exact lt_min h01 h02, fun i j hij ↦ ?_⟩
        have hc01 : padicValInt 3 (m 0 1) = nuL 3 m := by rw [hnuL]; omega
        have hc02 : padicValInt 3 (m 0 2) = nuL 3 m := by rw [hnuL]; omega
        exact fin4_lt_cases (P := fun a b ↦ padicValInt 3 (m a b) = nuL 3 m) hc01 hc02
          (h123.1.symm.trans hc02) h03_cond.2.2.2
          (h03_cond.2.1.symm.trans h03_cond.2.2.2)
          (h03_cond.2.2.1.symm.trans h03_cond.2.2.2) hij
      · rintro ⟨c, hc, hall⟩
        have hc_nu : nuL 3 m = c := by
          rw [hnuL, hall 0 1 (by decide), hall 0 2 (by decide), min_self]
        rw [htoz, he2_eq, tozEntry_of_val_three m hcond rfl]
        simp only [hall 0 1 (by decide), hall 0 2 (by decide), hall 1 2 (by decide),
          and_self, ↓reduceIte]
        change (1 : ℚ) + 1 + (if 0 < padicValInt 3 (m 0 3) ∧
            padicValInt 3 (m 0 3) = padicValInt 3 (m 1 3) ∧
            padicValInt 3 (m 0 3) = padicValInt 3 (m 2 3) ∧
            padicValInt 3 (m 0 3) ≤ nuL 3 m then
          (3 : ℚ) ^ ((padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ)) else 0) = 3
        simp only [hall 0 3 (by decide), hall 1 3 (by decide), hall 2 3 (by decide),
          hc, hc_nu, le_refl, and_self, ↓reduceIte, sub_self, zpow_zero]
        norm_num
    have hle3 : toz m 3 ≤ 3 := by
      have := toz_le_sub_one (by decide : 1 ≤ 4) m hp3; norm_num at this; exact this
    constructor
    · intro hm3; refine lt_of_le_of_ne hle3 fun heq3 ↦ ?_
      obtain ⟨c, hc, hall⟩ := hconst_iff.mp heq3
      exact not_pAdicRealizable_of_const_padicValInt hnz hp3 (by decide) hc hall hm3
    · intro hlt
      by_cases hlt_nu : ∃ i j : Fin 4, i < j ∧ padicValInt 3 (m i j) < nuL 3 m
      · exact pAdicRealizable_four_of_lt_nuL_entry htri hsq hnz hp3 hlt_nu
      · push Not at hlt_nu
        obtain ⟨σ, hu01_val, hnu_all, _, _⟩ :=
          exists_perm_nuL_zero_one (by decide) htri hnz hp3 hlt_nu
        let m' := m.perm σ; let u := scaleDivScheme m' ((3 : ℤ) ^ nuL 3 m) hnu_all
        have hu01 : ¬ (3 : ℤ) ∣ u 0 1 :=
          scaleDivScheme_not_dvd_of_eq (hnz.perm σ) hp3 hnu_all (by decide) hu01_val
        have hcard : (forbSet (by decide) u 3).card < 3 := by
          by_contra hge3
          have hcard_eq : (forbSet (by decide) u 3).card = 3 :=
            le_antisymm ((Finset.card_le_univ _).trans_eq (ZMod.card 3)) (by omega)
          let v2 : ZMod 3 :=
            if (3 : ℤ) ∣ u 0 2 then 0 else (u 1 2 : ZMod 3) * (u 0 2 : ZMod 3)⁻¹
          let v3 : ZMod 3 :=
            if (3 : ℤ) ∣ u 0 3 then 0 else (u 1 3 : ZMod 3) * (u 0 3 : ZMod 3)⁻¹
          have hsub : forbSet (by decide) u 3 ⊆ {0, v2, v3} := fun x hx ↦ by
            rw [forbSet_def] at hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; fin_cases j <;> simp [v2, v3]
          have hcard_sub : ({0, v2, v3} : Finset (ZMod 3)).card = 3 := le_antisymm
            Finset.card_le_three (by have h := Finset.card_le_card hsub; rwa [hcard_eq] at h)
          obtain ⟨hv20, hv30, hv23⟩ := card_three_insert_ne hcard_sub
          have h02_nd : ¬ (3 : ℤ) ∣ u 0 2 := fun h ↦ hv20 (by simp [v2, h])
          have h03_nd : ¬ (3 : ℤ) ∣ u 0 3 := fun h ↦ hv30 (by simp [v3, h])
          have h12_nd : ¬ (3 : ℤ) ∣ u 1 2 := fun h ↦
            hv20 (by simp [v2, h02_nd, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h])
          have h13_nd : ¬ (3 : ℤ) ∣ u 1 3 := fun h ↦
            hv30 (by simp [v3, h03_nd, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h])
          have h23_nd : ¬ (3 : ℤ) ∣ u 2 3 := fun h23 ↦ by
            have hpl := (hasSquare_def _).mp
              (scaleDivScheme_hasSquare (hsq.perm σ) (pow_ne_zero _ (by decide)) hnu_all)
              0 1 2 3 (by decide) (by decide) (by decide)
            rw [pluckerQuad_def] at hpl
            have hpl_z := congrArg (Int.cast : ℤ → ZMod 3) hpl; push_cast at hpl_z
            rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h23, mul_zero, zero_sub] at hpl_z
            have h02' := ZMod.mul_inv_of_unit _ ((zmod_prime_isUnit_iff hp3 _).mpr h02_nd)
            have h03' := ZMod.mul_inv_of_unit _ ((zmod_prime_isUnit_iff hp3 _).mpr h03_nd)
            apply hv23; simp only [v2, v3, h02_nd, h03_nd, ↓reduceIte]
            linear_combination (u 0 2 : ZMod 3)⁻¹ * (u 0 3 : ZMod 3)⁻¹ * hpl_z -
              (u 1 2 : ZMod 3) * (u 0 2 : ZMod 3)⁻¹ * h03' +
              (u 1 3 : ZMod 3) * (u 0 3 : ZMod 3)⁻¹ * h02'
          have ev : ∀ x y : Fin 4, x < y → ¬ (3 : ℤ) ∣ u x y →
              padicValInt 3 (m' x y) = nuL 3 m := fun x y hxy hnd ↦
            padicValInt_eq_of_not_dvd_scaled (hnz.perm σ) hp3 hnu_all hxy hnd
          have hall_m' : ∀ a b : Fin 4, a < b → padicValInt 3 (m' a b) = nuL 3 m :=
            fun a b hab ↦ fin4_lt_cases (P := fun x y ↦ padicValInt 3 (m' x y) = nuL 3 m)
              hu01_val (ev 0 2 (by decide) h02_nd) (ev 1 2 (by decide) h12_nd)
              (ev 0 3 (by decide) h03_nd) (ev 1 3 (by decide) h13_nd) (ev 2 3 (by decide) h23_nd)
              hab
          have hall_m : ∀ i j : Fin 4, i < j → padicValInt 3 (m i j) = nuL 3 m := fun i j hij ↦ by
            rcases lt_trichotomy (σ⁻¹ i) (σ⁻¹ j) with hlt' | heq' | hgt'
            · simpa [m'] using hall_m' _ _ hlt'
            · exact absurd (σ⁻¹.injective heq') hij.ne
            · have h := hall_m' _ _ hgt'
              dsimp only [m'] at h; rw [NScheme.perm_apply] at h
              change padicValInt 3 (m (σ (σ.symm j)) (σ (σ.symm i))) = nuL 3 m at h
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, m.skew i j,
                padicValInt_neg_eq] at h
              exact h
          have h3 := hconst_iff.mpr ⟨nuL 3 m, by rw [hnuL]; exact lt_min h01 h02, hall_m⟩
          linarith
        exact pAdicRealizable_of_perm_forbSet (by decide) htri hsq hp3 σ hnu_all hu01 hcard
  · exact ⟨fun _ ↦ by rw [toz_eq_zero_of_not m (by tauto)]; norm_num,
      fun _ ↦ pAdicRealizable_of_not_dvd_g123 (by decide) htri hsq hp3 hdiv3⟩

/-- Exact `Theorem torus` for `2 ≤ N ≤ 4`: an `N`-scheme with `m.AllNonzero` is realizable on
a torus if and only if `HasTriangle m`, `HasSquare m`, and `HasCircledast m`. -/
theorem realizableOnTorus_iff_circledast_of_le_four {N : ℕ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4)
    {m : NScheme N} (hnz : m.AllNonzero) :
    RealizableOnTorus m ↔ HasTriangle m ∧ HasSquare m ∧ HasCircledast m := by
  rcases (by omega : N = 2 ∨ N = 3 ∨ N = 4) with rfl | rfl | rfl
  · exact ⟨fun hm ↦ ⟨hm.hasTriangle hnz, hm.hasSquare,
      (hasCircledast_def m).mpr fun p hp hp2 ↦ by exfalso; have := hp.two_le; omega⟩,
      fun _ ↦ realizableOnTorus_two m⟩
  · rw [realizableOnTorus_iff_pAdicRealizable (by decide) hnz, hasCircledast_def]
    refine and_congr_right fun ht ↦ and_congr_right fun _ ↦
      ⟨fun hp p hpp hp3 ↦ ?_, fun hc p hpp hp3 ↦ ?_⟩ <;>
      · obtain rfl : p = 2 := by have := hpp.two_le; omega
        first
          | exact (pAdicRealizable_two_iff_toz_lt_of_three ht hnz).mp
              (hp 2 Nat.prime_two (by decide))
          | exact (pAdicRealizable_two_iff_toz_lt_of_three ht hnz).mpr
              (hc 2 Nat.prime_two (by decide))
  · rw [realizableOnTorus_iff_pAdicRealizable (by decide) hnz, hasCircledast_def]
    refine and_congr_right fun ht ↦ and_congr_right fun hs ↦
      ⟨fun hp p hpp hp4 ↦ ?_, fun hc p hpp hp4 ↦ ?_⟩ <;>
      · rcases (by have := hpp.two_le; omega : p = 2 ∨ p = 3) with rfl | rfl
        · first
            | exact (pAdicRealizable_two_iff_toz_lt_of_four ht hs hnz).mp
                (hp 2 Nat.prime_two (by decide))
            | exact (pAdicRealizable_two_iff_toz_lt_of_four ht hs hnz).mpr
                (hc 2 Nat.prime_two (by decide))
        · first
            | exact (pAdicRealizable_three_iff_toz_lt_of_four ht hs hnz).mp
                (hp 3 (by decide) (by decide))
            | exact (pAdicRealizable_three_iff_toz_lt_of_four ht hs hnz).mpr
                (hc 3 (by decide) (by decide))

/-- For a `4`-scheme with `m.AllNonzero` and `3 ∣ g123 m`, `\toz(\mathbf{m}; 3) < 3` holds if
and only if `HasCircledast3 m` (`kesisen.tex:346, 741-745`). -/
theorem toz_three_lt_three_iff_circledast3_of_four {m : NScheme 4} (hnz : m.AllNonzero)
    (hdiv3 : 3 ∣ g123 m) : toz m 3 < (3 : ℚ) ↔ HasCircledast3 m := by
  have hp3 : Nat.Prime 3 := by decide
  obtain ⟨hcond, h01, h02, hnuL, he2_eq, htoz⟩ := toz_four_eq m hnz hp3 hdiv3
  have hle3 : toz m 3 ≤ 3 := by
    have := toz_le_sub_one (by decide : 1 ≤ 4) m hp3; norm_num at this; exact this
  have hconst_to_toz : (∀ i j : Fin 4, i < j → padicValInt 3 (m i j) = padicValInt 3 (m 0 1)) →
      toz m 3 = 3 := by
    intro hall
    have hc_nu : nuL 3 m = padicValInt 3 (m 0 1) := by
      rw [hnuL, hall 0 2 (by decide), min_self]
    rw [htoz, he2_eq, tozEntry_of_val_three m hcond rfl]
    simp only [hall 0 2 (by decide), hall 1 2 (by decide), and_self, ↓reduceIte]
    change (1 : ℚ) + 1 + (if 0 < padicValInt 3 (m 0 3) ∧
        padicValInt 3 (m 0 3) = padicValInt 3 (m 1 3) ∧
        padicValInt 3 (m 0 3) = padicValInt 3 (m 2 3) ∧
        padicValInt 3 (m 0 3) ≤ nuL 3 m then
      (3 : ℚ) ^ ((padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ)) else 0) = 3
    simp only [hall 0 3 (by decide), hall 1 3 (by decide), hall 2 3 (by decide),
      hc_nu, h01, le_refl, and_self, ↓reduceIte, sub_self, zpow_zero]
    norm_num
  have htoz_to_const : toz m 3 = 3 →
      ∀ i j : Fin 4, i < j → padicValInt 3 (m i j) = padicValInt 3 (m 0 1) := by
    intro h3
    have he2_le := tozEntry_le_one m hp3 2; have he3_le := tozEntry_le_one m hp3 3
    have he2 : tozEntry m 3 2 = 1 := by linarith
    have he3 : tozEntry m 3 3 = 1 := by linarith
    have h123 : padicValInt 3 (m 0 2) = padicValInt 3 (m 1 2) ∧
        padicValInt 3 (m 0 2) = padicValInt 3 (m 0 1) := by
      rw [he2_eq] at he2; split_ifs at he2 with h
      · exact h
      · norm_num at he2
    have h03_cond : 0 < padicValInt 3 (m 0 3) ∧ padicValInt 3 (m 0 3) = padicValInt 3 (m 1 3) ∧
        padicValInt 3 (m 0 3) = padicValInt 3 (m 2 3) ∧
        padicValInt 3 (m 0 3) = nuL 3 m := by
      rw [tozEntry_of_val_three m hcond rfl] at he3; split_ifs at he3 with h
      · change (3 : ℚ) ^ ((padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ)) = 1 at he3
        have hle3' : padicValInt 3 (m 0 3) ≤ nuL 3 m := h.2.2.2
        have hge : 0 ≤ (padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ) := by
          by_contra hlt
          have h1 := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 3)
            (by omega : (padicValInt 3 (m 0 3) : ℤ) - (nuL 3 m : ℤ) < 0)
          rw [he3] at h1; norm_num at h1
        exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
      · norm_num at he3
    have hc_nu : nuL 3 m = padicValInt 3 (m 0 1) := by
      rw [hnuL, h123.2, min_self]
    intro i j hij
    exact fin4_lt_cases (P := fun a b ↦ padicValInt 3 (m a b) = padicValInt 3 (m 0 1))
      rfl h123.2 (h123.1.symm.trans h123.2) (h03_cond.2.2.2.trans hc_nu)
      (h03_cond.2.1.symm.trans (h03_cond.2.2.2.trans hc_nu))
      (h03_cond.2.2.1.symm.trans (h03_cond.2.2.2.trans hc_nu)) hij
  constructor
  · intro hlt
    rw [hasCircledast3_def]
    intro i j k l hij hjk hkl heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by
      have hi : i.val < 4 := i.isLt; have hj : j.val < 4 := j.isLt
      have hk : k.val < 4 := k.isLt; have hl : l.val < 4 := l.isLt
      have hij' : i.val < j.val := hij; have hjk' : j.val < k.val := hjk
      have hkl' : k.val < l.val := hkl
      refine ⟨by ext; omega, by ext; omega, by ext; omega, by ext; omega⟩
    have hall : ∀ a b : Fin 4, a < b → padicValInt 3 (m a b) = padicValInt 3 (m 0 1) :=
      fun a b hab ↦
        fin4_lt_cases (P := fun a b ↦ padicValInt 3 (m a b) = padicValInt 3 (m 0 1))
          rfl heq.1.symm heq.2.1.symm heq.2.2.1.symm heq.2.2.2.1.symm heq.2.2.2.2.symm hab
    have h3 := hconst_to_toz hall
    linarith
  · intro h3
    refine lt_of_le_of_ne hle3 fun heq3 ↦ ?_
    have hall := htoz_to_const heq3
    exact ((hasCircledast3_def m).mp h3) 0 1 2 3 (by decide) (by decide) (by decide)
      ⟨(hall 0 2 (by decide)).symm, (hall 1 2 (by decide)).symm, (hall 0 3 (by decide)).symm,
       (hall 1 3 (by decide)).symm, (hall 2 3 (by decide)).symm⟩

/-- Exact `N = 4` torus criterion in terms of `(△)`, `(□)`, `(⊛₂)`, and `(⊛₃)`
(`kesisen.tex:765`). -/
theorem realizableOnTorus_four_iff_circledast2_circledast3 {m : NScheme 4} (hnz : m.AllNonzero) :
    RealizableOnTorus m ↔
      HasTriangle m ∧ HasSquare m ∧ (2 ∣ g123 m → HasCircledast2 m) ∧
        (3 ∣ g123 m → HasCircledast3 m) := by
  rw [realizableOnTorus_iff_pAdicRealizable (by decide) hnz]
  refine and_congr_right fun ht ↦ and_congr_right fun hs ↦ ?_
  constructor
  · intro hp
    refine ⟨fun hdiv2 ↦ (hasCircledast2_def m).mpr fun i j k hij hjk ↦
        (hasTripleCircledast2_def _ _ _).mpr fun heq ↦ ?_,
      fun hdiv3 ↦ (toz_three_lt_three_iff_circledast3_of_four hnz hdiv3).mp
        ((pAdicRealizable_three_iff_toz_lt_of_four ht hs hnz).mp (hp 3 (by decide) (by decide)))⟩
    · have h01 : 0 < padicValInt 2 (m 0 1) := padicValInt_pos_of_dvd Nat.prime_two
        (allnz hnz (by decide : (0 : Fin 4) < 1)) (by
          have hd : 2 ∣ Int.gcd (m 0 1) (m 0 2) := by rwa [g123_eq_of_le m (by decide)] at hdiv2
          exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left _ _))
      have h02 : 0 < padicValInt 2 (m 0 2) := padicValInt_pos_of_dvd Nat.prime_two
        (allnz hnz (by decide : (0 : Fin 4) < 2)) (by
          have hd : 2 ∣ Int.gcd (m 0 1) (m 0 2) := by rwa [g123_eq_of_le m (by decide)] at hdiv2
          exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_right _ _))
      have h12 : 0 < padicValInt 2 (m 1 2) := by
        have ht012 := triangle_padicValInt ht hnz Nat.prime_two
          (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)
        omega
      have hij_pos : 0 < padicValInt 2 (m i j) := by
        have hi : i.val < 4 := i.isLt; have hj : j.val < 4 := j.isLt; have hk : k.val < 4 := k.isLt
        have hij' : i.val < j.val := hij; have hjk' : j.val < k.val := hjk
        rcases (by simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; omega :
            (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      exact not_pAdicRealizable_two_of_triple_eq hnz hij (hij.trans hjk) hjk hij_pos
        heq.1 heq.2 (hp 2 Nat.prime_two (by decide))
  · rintro ⟨h2, h3⟩ p hp hp4
    rcases (by have := hp.two_le; omega : p = 2 ∨ p = 3) with rfl | rfl
    · by_cases hdiv2 : 2 ∣ g123 m
      · have hc2 := h2 hdiv2
        rw [pAdicRealizable_two_iff_toz_lt_of_four ht hs hnz]
        by_contra hge2
        push Not at hge2
        obtain ⟨_, _, _, _, he2_eq, htoz⟩ := toz_four_eq m hnz Nat.prime_two hdiv2
        have he3_le := tozEntry_le_one m Nat.prime_two 3
        have he2_eq0 : tozEntry m 2 2 = 0 := by
          rw [he2_eq]; split_ifs with heq
          · have h012 := (hasCircledast2_def m).mp hc2 0 1 2 (by decide) (by decide)
            rw [hasTripleCircledast2_def] at h012
            exact absurd ⟨heq.2.symm, heq.2.symm.trans heq.1⟩ h012
          · rfl
        have he3_1 : tozEntry m 2 3 = 1 := by linarith
        have he3_eq := tozEntry_of_val_three m (by
          refine ⟨Nat.prime_two, by decide, ?_, hdiv2⟩
          exact Nat.lt_of_lt_of_le (by decide) (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
            rw [g123_eq_of_le m (by decide)]
            exact Int.gcd_ne_zero_left (allnz hnz (by decide : (0 : Fin 4) < 1)))) hdiv2))
          (j := (3 : Fin 4)) rfl
        rw [he3_eq] at he3_1
        split_ifs at he3_1 with hc3
        · change (2 : ℚ) ^ ((padicValInt 2 (m 0 3) : ℤ) - (nuL 2 m : ℤ)) = 1 at he3_1
          have hle_nu : padicValInt 2 (m 0 3) ≤ nuL 2 m := hc3.2.2.2
          have hge0 : 0 ≤ (padicValInt 2 (m 0 3) : ℤ) - (nuL 2 m : ℤ) := by
            by_contra hlt0
            have h1 := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 2)
              (by omega : (padicValInt 2 (m 0 3) : ℤ) - (nuL 2 m : ℤ) < 0)
            rw [he3_1] at h1; norm_num at h1
          have heq_nu : padicValInt 2 (m 0 3) = nuL 2 m := by omega
          have hnuL : nuL 2 m = min (padicValInt 2 (m 0 1)) (padicValInt 2 (m 0 2)) := by
            rw [nuL_def, g123_eq_of_le m (by decide)]
            exact padicValNat_gcd_eq_min Nat.prime_two
              (allnz hnz (by decide : (0 : Fin 4) < 1))
              (allnz hnz (by decide : (0 : Fin 4) < 2))
          rcases min_cases (padicValInt 2 (m 0 1)) (padicValInt 2 (m 0 2)) with
              ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have h_1 : padicValInt 2 (m 0 1) = nuL 2 m := (hnuL.trans hmin).symm
            have h013 := (hasCircledast2_def m).mp hc2 0 1 3 (by decide) (by decide)
            rw [hasTripleCircledast2_def] at h013
            exact absurd ⟨h_1.trans heq_nu.symm, h_1.trans (heq_nu.symm.trans hc3.2.1)⟩ h013
          · have h_2 : padicValInt 2 (m 0 2) = nuL 2 m := (hnuL.trans hmin).symm
            have h023 := (hasCircledast2_def m).mp hc2 0 2 3 (by decide) (by decide)
            rw [hasTripleCircledast2_def] at h023
            exact absurd ⟨h_2.trans heq_nu.symm, h_2.trans (heq_nu.symm.trans hc3.2.2.1)⟩ h023
        · norm_num at he3_1
      · exact pAdicRealizable_of_not_dvd_g123 (by decide) ht hs Nat.prime_two hdiv2
    · by_cases hdiv3 : 3 ∣ g123 m
      · exact (pAdicRealizable_three_iff_toz_lt_of_four ht hs hnz).mpr
          ((toz_three_lt_three_iff_circledast3_of_four hnz hdiv3).mpr (h3 hdiv3))
      · exact pAdicRealizable_of_not_dvd_g123 (by decide) ht hs (by decide) hdiv3

/-! ### 2. Even-`k` Farey Clique Bound (`Remark L639`) -/

/-- For even `k > 0`, no three primitive slopes form a triangle in `kFareyGraph k`. -/
theorem kFareyGraph_clique_le_two_of_even {k : ℤ} (hk : 0 < k) (heven : Even k)
    (v : Fin 3 → PrimitiveSlope) :
    ¬ (∀ i j, i ≠ j → (kFareyGraph k).Adj (v i) (v j)) := by
  intro hadj
  let u : Fin 3 → Fin 2 → ℤ := fun i ↦ ![(v i).1.1, (v i).1.2]
  let m : NScheme 3 := NScheme.ofUpper fun i j _ ↦ u i 0 * u j 1 - u i 1 * u j 0
  have hm_real : RealizableOnTorus m := realizableOnTorus_of_vectors m u
    (fun i ↦ Or.inr ((isPrimitiveVec_fin2_iff_gcd _).mpr (v i).2))
    (fun i j hij ↦ by rw [NScheme.ofUpper_apply_lt _ hij])
  have hm_abs : ∀ i j : Fin 3, i < j → |m i j| = k := fun i j hij ↦ by
    rw [NScheme.ofUpper_apply_lt _ hij]; exact (kFareyGraph_adj.mp (hadj i j hij.ne)).2
  have hm_nz : m.AllNonzero := m.allNonzero_def.mpr fun i j hij h0 ↦ by
    have h := hm_abs i j hij; rw [h0, abs_zero] at h; exact hk.ne' h.symm
  have hlt2 := ((hasCircledast_def m).mp
    ((realizableOnTorus_iff_circledast_of_le_four (by decide) (by decide) hm_nz).mp
      hm_real).2.2) 2 Nat.prime_two (by decide)
  have hk_dvd2 : (2 : ℤ) ∣ k := by obtain ⟨r, hr⟩ := heven; exact ⟨r, by linarith⟩
  have hk_pos : 0 < padicValInt 2 k := padicValInt_pos_of_dvd Nat.prime_two hk.ne' hk_dvd2
  have hp_eq : ∀ i j : Fin 3, i < j → padicValInt 2 (m i j) = padicValInt 2 k := fun i j hij ↦
    (abs_eq hk.le |>.mp (hm_abs i j hij)).elim (fun h ↦ by rw [h])
      (fun h ↦ by rw [h, padicValInt_neg_eq])
  have hdvd2 : ∀ i j : Fin 3, i < j → (2 : ℤ) ∣ m i j := fun i j hij ↦
    (abs_eq hk.le |>.mp (hm_abs i j hij)).elim (· ▸ hk_dvd2) (· ▸ dvd_neg.mpr hk_dvd2)
  have hdiv_g : 2 ∣ g123 m := by
    rw [g123_eq_of_le m (by decide)]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (hdvd2 0 1 (by decide))
      (hdvd2 0 2 (by decide)))
  have hg1 : 1 < g123 m := Nat.prime_two.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    rw [g123_eq_of_le m (by decide)]
    exact Int.gcd_ne_zero_left (allnz hm_nz (by decide : (0 : Fin 3) < 1)))) hdiv_g)
  have hcond : Nat.Prime 2 ∧ 3 ≤ 3 ∧ 1 < g123 m ∧ 2 ∣ g123 m :=
    ⟨Nat.prime_two, le_rfl, hg1, hdiv_g⟩
  have htoz2 : toz m 2 = 2 := by
    rw [toz_def, Fin.sum_univ_three, tozEntry_of_val_zero m 2 rfl, tozEntry_of_val_one m hcond rfl,
      tozEntry_of_val_two m hcond rfl]
    change 0 + 1 + (if 0 < padicValInt 2 (m 0 2) ∧
        padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
        padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1) then 1 else 0) = 2
    rw [hp_eq 0 1 (by decide), hp_eq 0 2 (by decide), hp_eq 1 2 (by decide)]
    simp only [hk_pos, and_self, ↓reduceIte]
    norm_num
  norm_num at hlt2; linarith

/-- For even `k > 0`, any finite clique in `kFareyGraph k` has cardinality at most `2`. -/
theorem kFareyGraph_isClique_card_le_two_of_even {k : ℤ} (hk : 0 < k) (heven : Even k)
    {s : Finset PrimitiveSlope} (hs : (kFareyGraph k).IsClique (s : Set PrimitiveSlope)) :
    s.card ≤ 2 := by
  by_contra hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ s.card)
  let e : Fin 3 ≃ t := (Finset.equivFinOfCardEq ht).symm
  exact kFareyGraph_clique_le_two_of_even hk heven (fun i ↦ (e i).1) fun i j hij ↦
    hs (hts (e i).2) (hts (e j).2) fun heq ↦ hij (e.injective (Subtype.ext heq))

/-! ### 3. `Corollary kolayca` -/

/-- `Corollary kolayca (2)`: if an `N`-scheme (`3 ≤ N`) satisfies `HasTriangle`, `HasSquare`, and
`m.AllNonzero`, and there exists a triple `i < j < k` whose common pairwise GCD `gcd(m_{ij},
m_{ik})` has zero `p`-adic valuation for every prime `p ≤ N`, then `m` is realizable on a
torus. -/
theorem kolayca_two {N : ℕ} {m : NScheme N} (htri : HasTriangle m) (hsq : HasSquare m)
    (hnz : m.AllNonzero)
    (h : ∃ i j k : Fin N, i < j ∧ j < k ∧
      ∀ p : ℕ, p.Prime → p ≤ N → padicValNat p (Int.gcd (m i j) (m i k)) = 0) :
    RealizableOnTorus m := by
  obtain ⟨i, j, k, hij, hjk, hpad⟩ := h
  have hN2 : 2 ≤ N := by have := hij.trans hjk; omega
  refine (realizableOnTorus_iff_pAdicRealizable hN2 hnz).mpr ⟨htri, hsq, fun p hp hpN ↦ ?_⟩
  have hval0 := hpad p hp hpN.le; rw [Nat.padicValNat_def] at hval0
  have hndvd : ¬ p ∣ Int.gcd (m i j) (m i k) :=
    (Nat.multiplicity_eq_zero_iff.mp hval0).resolve_left hp.ne_one |>.resolve_left
      (Int.gcd_ne_zero_left (allnz hnz hij))
  have hex : ¬ (p : ℤ) ∣ m i j ∨ ¬ (p : ℤ) ∣ m i k := by
    by_contra hboth; push Not at hboth
    exact hndvd (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hboth.1 hboth.2))
  exact hex.elim (fun h1 ↦ pAdicRealizable_of_exists_unit hN2 htri hsq hp ⟨i, j, hij, h1⟩)
    (fun h2 ↦ pAdicRealizable_of_exists_unit hN2 htri hsq hp ⟨i, k, hij.trans hjk, h2⟩)

/-- `Corollary kolayca (1)`: if an `N`-scheme (`3 ≤ N`) satisfies `HasTriangle`, `HasSquare`, and
`m.AllNonzero`, and there exists a triple `i < j < k` with `gcd(m_{ij}, m_{ik}) = 1`, then `m` is
realizable on a torus. -/
theorem kolayca_one {N : ℕ} {m : NScheme N} (htri : HasTriangle m) (hsq : HasSquare m)
    (hnz : m.AllNonzero)
    (h : ∃ i j k : Fin N, i < j ∧ j < k ∧ Int.gcd (m i j) (m i k) = 1) :
    RealizableOnTorus m := by
  obtain ⟨i, j, k, hij, hjk, h1⟩ := h
  exact kolayca_two htri hsq hnz
    ⟨i, j, k, hij, hjk, fun _ _ _ ↦ by rw [h1, Nat.padicValNat_def]; simp⟩

/-- `Corollary kolayca` (converse): if `m.AllNonzero` and there exists a prime `p < N` such that
`padicValInt p (m i j) = c > 0` is constant across all `i < j`, then `m` is not realizable on a
torus. -/
theorem kolayca_converse {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero)
    (h : ∃ p : ℕ, p.Prime ∧ p < N ∧ ∃ c : ℕ, 0 < c ∧
      ∀ i j : Fin N, i < j → padicValInt p (m i j) = c) :
    ¬ RealizableOnTorus m := by
  obtain ⟨p, hp, hpN, c, hc, hconst⟩ := h
  exact fun hm ↦ not_pAdicRealizable_of_const_padicValInt hnz hp hpN hc hconst
    (hm.pAdicRealizable hnz hp)

end Papers.arxiv_2508_16323
