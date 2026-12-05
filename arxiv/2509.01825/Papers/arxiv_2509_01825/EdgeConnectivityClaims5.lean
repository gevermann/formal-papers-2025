module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claim 5 for `Lemma 4.6` (`\lambda \in \{3, 4\}`)

This module formalizes Claim 5 of `Lemma 4.6` in Mafunda (`arXiv:2509.01825`, Section 5):
for any `(B1)`–`(B6)` sequence `X : Fin (d + 1) → ℕ` (`d ≥ 6`, `\lambda \in \{3, 4\}`) with no
interior layer of size `1` not beaten by any other such sequence, the prefix is
`(X 0, X 1, X 2) = (1, \lambda, \lambda - 1)`.

## Main declarations

- `Papers.arxiv_2509_01825.claim5_prefix`: Claim 5 (`X 0 = 1 ∧ X 1 = lam ∧ X 2 = lam - 1`).

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claim 5).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Claim 5 (`\lambda \in \{3, 4\}`) -/

private lemma sum_fin5_adj {d : ℕ} (hd : 7 ≤ d) (f : Fin (d + 1) → ℕ) :
    ∑ k ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} :
      Finset (Fin d)), f k.castSucc * f k.succ =
      f ⟨1, by omega⟩ * f ⟨2, by omega⟩ + f ⟨2, by omega⟩ * f ⟨3, by omega⟩ +
      f ⟨3, by omega⟩ * f ⟨4, by omega⟩ + f ⟨4, by omega⟩ * f ⟨5, by omega⟩ +
      f ⟨5, by omega⟩ * f ⟨6, by omega⟩ := by
  have h1 : (⟨1, by omega⟩ : Fin d) ∉
      ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin d)) := by
    simp [Fin.ext_iff]
  have h2 : (⟨2, by omega⟩ : Fin d) ∉
      ({⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin d)) := by
    simp [Fin.ext_iff]
  have h3 : (⟨3, by omega⟩ : Fin d) ∉
      ({⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin d)) := by
    simp [Fin.ext_iff]
  have h4 : (⟨4, by omega⟩ : Fin d) ≠ ⟨5, by omega⟩ := Fin.ne_of_val_ne (by simp)
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_pair h4]
  simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.reduceAdd]; ring

private lemma sum_fin7_tail_adj {d : ℕ} (hd8 : 8 ≤ d) (f : Fin (d + 1) → ℕ) :
    ∑ k ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
      ⟨d - 4, by omega⟩, ⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} :
        Finset (Fin d)),
      f k.castSucc * f k.succ =
      f ⟨1, by omega⟩ * f ⟨2, by omega⟩ + f ⟨2, by omega⟩ * f ⟨3, by omega⟩ +
      f ⟨3, by omega⟩ * f ⟨4, by omega⟩ + f ⟨d - 4, by omega⟩ * f ⟨d - 3, by omega⟩ +
      f ⟨d - 3, by omega⟩ * f ⟨d - 2, by omega⟩ + f ⟨d - 2, by omega⟩ * f ⟨d - 1, by omega⟩ +
      f ⟨d - 1, by omega⟩ * f ⟨d, by omega⟩ := by
  have h1 : (⟨1, by omega⟩ : Fin d) ∉
      ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨d - 4, by omega⟩,
        ⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} : Finset (Fin d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]; omega
  have h2 : (⟨2, by omega⟩ : Fin d) ∉
      ({⟨3, by omega⟩, ⟨d - 4, by omega⟩,
        ⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} : Finset (Fin d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]; omega
  have h3 : (⟨3, by omega⟩ : Fin d) ∉
      ({⟨d - 4, by omega⟩, ⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} :
        Finset (Fin d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]; omega
  have h4 : (⟨d - 4, by omega⟩ : Fin d) ∉
      ({⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} : Finset (Fin d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]; omega
  have h5 : (⟨d - 3, by omega⟩ : Fin d) ∉
      ({⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} : Finset (Fin d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]; omega
  have h6 : (⟨d - 2, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ :=
    Fin.ne_of_val_ne (by simp; omega)
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_pair h6]
  have e8 : (⟨d - 4, by omega⟩ : Fin d).succ = ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
  have e10 : (⟨d - 3, by omega⟩ : Fin d).succ = ⟨d - 2, by omega⟩ := Fin.ext (by simp; omega)
  have e12 : (⟨d - 2, by omega⟩ : Fin d).succ = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
  have e14 : (⟨d - 1, by omega⟩ : Fin d).succ = ⟨d, by omega⟩ := Fin.ext (by simp; omega)
  rw [e8, e10, e12, e14]
  change f ⟨1, by omega⟩ * f ⟨2, by omega⟩ + (f ⟨2, by omega⟩ * f ⟨3, by omega⟩ +
    (f ⟨3, by omega⟩ * f ⟨4, by omega⟩ + (f ⟨d - 4, by omega⟩ * f ⟨d - 3, by omega⟩ +
    (f ⟨d - 3, by omega⟩ * f ⟨d - 2, by omega⟩ + (f ⟨d - 2, by omega⟩ * f ⟨d - 1, by omega⟩ +
    f ⟨d - 1, by omega⟩ * f ⟨d, by omega⟩))))) = _
  ring

private lemma hf_tail_le_d7 (lam x2 x3 c e : ℕ) (hlam : 1 ≤ lam) (hx2 : lam ≤ x2)
    (hx3 : 2 ≤ x3) (hc : lam - 1 ≤ c) (he : lam ≤ e) :
    lam * x2 + x2 * x3 + x3 * 2 + 2 * c + c * e ≤
    lam * (lam - 1) + (lam - 1) * 2 + 2 * x3 +
      x3 * (c + (x2 + 1 - lam)) + (c + (x2 + 1 - lam)) * e := by
  have h1 : lam ≤ x2 + 1 := by omega
  have hlam' : (1 : ℤ) ≤ lam := by exact_mod_cast hlam
  have hx2' : (lam : ℤ) ≤ x2 := by exact_mod_cast hx2
  have hx3' : (2 : ℤ) ≤ x3 := by exact_mod_cast hx3
  have hc' : (lam : ℤ) - 1 ≤ c := by omega
  have he' : (lam : ℤ) ≤ e := by exact_mod_cast he
  zify [hlam, h1]
  nlinarith only [hlam', hx2', hx3', hc', he']

private lemma hf_tail_le_ge8 (lam x2 x3 a b c e : ℕ) (hlam : 1 ≤ lam) (hx2 : lam ≤ x2)
    (hx3 : 2 ≤ x3) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : lam - 1 ≤ c) (he : lam ≤ e) :
    lam * x2 + x2 * x3 + x3 * 2 + a * b + b * c + c * e ≤
    lam * (lam - 1) + (lam - 1) * 2 + 2 * 2 +
      a * (b + (x3 - 2)) + (b + (x3 - 2)) * (c + (x2 + 1 - lam)) +
      (c + (x2 + 1 - lam)) * e := by
  have h1 : lam ≤ x2 + 1 := by omega
  have hlam' : (1 : ℤ) ≤ lam := by exact_mod_cast hlam
  have hx2' : (lam : ℤ) ≤ x2 := by exact_mod_cast hx2
  have hx3' : (2 : ℤ) ≤ x3 := by exact_mod_cast hx3
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (lam : ℤ) - 1 ≤ c := by omega
  have he' : (lam : ℤ) ≤ e := by exact_mod_cast he
  zify [hlam, h1, hx3]
  nlinarith only [hlam', hx2', hx3', ha', hb', hc', he']

private lemma claim5_gt6_hf_ge8 {n d lam : ℕ} (hd8 : 8 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X X' : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    {i2 i3 idm3 idm2 : Fin (d + 1)}
    (hi2_eq : i2 = ⟨2, by omega⟩) (hi3_eq : i3 = ⟨3, by omega⟩)
    (hidm3_eq : idm3 = ⟨d - 3, by omega⟩) (hidm2_eq : idm2 = ⟨d - 2, by omega⟩)
    (h1_eq : X ⟨1, by omega⟩ = lam) (hx4_eq : X ⟨4, by omega⟩ = 2)
    (hxi2_ge : lam ≤ X i2) (hxi3_ge : 3 ≤ X i3)
    (hxidm3_ge2 : 2 ≤ X idm3) (hxidm2_ge_lam1 : lam - 1 ≤ X idm2)
    (hdm1_ge : lam ≤ X ⟨d - 1, by omega⟩)
    (hX'2 : X' i2 = lam - 1) (hX'3 : X' i3 = 2)
    (hX'm3 : X' idm3 = X idm3 + (X i3 - 2)) (hX'm2 : X' idm2 = X idm2 + (X i2 + 1 - lam))
    (hnotT : ∀ k : Fin (d + 1), k.val ≠ 2 → k.val ≠ 3 → k.val ≠ d - 3 → k.val ≠ d - 2 →
      X' k = X k) :
    seqF X ≤ seqF X' := by
  have hX'1 : X' ⟨1, by omega⟩ = lam := by
    rw [hnotT ⟨1, by omega⟩ (by simp) (by simp) (by change 1 ≠ d - 3; omega)
      (by change 1 ≠ d - 2; omega), h1_eq]
  have hX'4 : X' ⟨4, by omega⟩ = 2 := by
    rw [hnotT ⟨4, by omega⟩ (by simp) (by simp) (by change 4 ≠ d - 3; omega)
      (by change 4 ≠ d - 2; omega), hx4_eq]
  have hX'dm4 : X' ⟨d - 4, by omega⟩ = X ⟨d - 4, by omega⟩ :=
    hnotT ⟨d - 4, by omega⟩ (by change d - 4 ≠ 2; omega) (by change d - 4 ≠ 3; omega)
      (by change d - 4 ≠ d - 3; omega) (by change d - 4 ≠ d - 2; omega)
  have hX'dm1 : X' ⟨d - 1, by omega⟩ = X ⟨d - 1, by omega⟩ :=
    hnotT ⟨d - 1, by omega⟩ (by change d - 1 ≠ 2; omega) (by change d - 1 ≠ 3; omega)
      (by change d - 1 ≠ d - 3; omega) (by change d - 1 ≠ d - 2; omega)
  have hX'd : X' ⟨d, by omega⟩ = 1 := by
    rw [hnotT ⟨d, by omega⟩ (by change d ≠ 2; omega) (by change d ≠ 3; omega)
      (by change d ≠ d - 3; omega) (by change d ≠ d - 2; omega),
      (Fin.ext (by simp) : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d), hB.b6]
  obtain ⟨S, hS_def⟩ : ∃ S : Finset (Fin d),
      S = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
        ⟨d - 4, by omega⟩, ⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} :=
    ⟨_, rfl⟩
  have hf_out : ∀ k ∈ Finset.univ \ S,
      X' k.castSucc * X' k.succ = X k.castSucc * X k.succ := by
    intro k hk
    have hnotS : k ∉ S := (Finset.mem_sdiff.mp hk).2
    have hk1 : k.val ≠ 1 := fun h ↦ hnotS (by
      have : k = ⟨1, by omega⟩ := Fin.ext h; simp [hS_def, this])
    have hk2 : k.val ≠ 2 := fun h ↦ hnotS (by
      have : k = ⟨2, by omega⟩ := Fin.ext h; simp [hS_def, this])
    have hk3 : k.val ≠ 3 := fun h ↦ hnotS (by
      have : k = ⟨3, by omega⟩ := Fin.ext h; simp [hS_def, this])
    have hk4 : k.val ≠ d - 4 := fun h ↦ hnotS (by
      have : k = ⟨d - 4, by omega⟩ := Fin.ext h; simp [hS_def, this])
    have hk5 : k.val ≠ d - 3 := fun h ↦ hnotS (by
      have : k = ⟨d - 3, by omega⟩ := Fin.ext h; simp [hS_def, this])
    have hk6 : k.val ≠ d - 2 := fun h ↦ hnotS (by
      have : k = ⟨d - 2, by omega⟩ := Fin.ext h; simp [hS_def, this])
    have hk7 : k.val ≠ d - 1 := fun h ↦ hnotS (by
      have : k = ⟨d - 1, by omega⟩ := Fin.ext h; simp [hS_def, this])
    rw [hnotT k.castSucc (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega),
      hnotT k.succ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega)]
  have hfS_X : ∑ k ∈ S, X k.castSucc * X k.succ =
      lam * X i2 + X i2 * X i3 + X i3 * 2 +
        X ⟨d - 4, by omega⟩ * X idm3 + X idm3 * X idm2 +
        X idm2 * X ⟨d - 1, by omega⟩ + X ⟨d - 1, by omega⟩ * 1 := by
    rw [hS_def, sum_fin7_tail_adj hd8 X, ← hi2_eq, ← hi3_eq, ← hidm3_eq, ← hidm2_eq,
      h1_eq, hx4_eq, (Fin.ext (by simp) : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d), hB.b6]
  have hfS_X' : ∑ k ∈ S, X' k.castSucc * X' k.succ =
      lam * (lam - 1) + (lam - 1) * 2 + 2 * 2 +
        X ⟨d - 4, by omega⟩ * (X idm3 + (X i3 - 2)) +
        (X idm3 + (X i3 - 2)) * (X idm2 + (X i2 + 1 - lam)) +
        (X idm2 + (X i2 + 1 - lam)) * X ⟨d - 1, by omega⟩ +
        X ⟨d - 1, by omega⟩ * 1 := by
    rw [hS_def, sum_fin7_tail_adj hd8 X', ← hi2_eq, ← hi3_eq, ← hidm3_eq, ← hidm2_eq,
      hX'1, hX'4, hX'dm4, hX'dm1, hX'd, hX'2, hX'3, hX'm3, hX'm2]
  rw [seqF_def, seqF_def]
  have h1 := Finset.sum_sdiff (Finset.subset_univ S)
    (f := fun k : Fin d ↦ X' k.castSucc * X' k.succ)
  have h2 := Finset.sum_sdiff (Finset.subset_univ S)
    (f := fun k : Fin d ↦ X k.castSucc * X k.succ)
  have hcongr : ∑ k ∈ Finset.univ \ S, X' k.castSucc * X' k.succ =
      ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ :=
    Finset.sum_congr rfl hf_out
  rw [← h1, ← h2, hcongr, hfS_X, hfS_X', mul_one]
  refine Nat.add_le_add_left (Nat.add_le_add_right ?_ _) _
  exact hf_tail_le_ge8 lam (X i2) (X i3) (X ⟨d - 4, by omega⟩) (X idm3) (X idm2)
    (X ⟨d - 1, by omega⟩) (by omega) hxi2_ge (by omega)
    (h_all2 ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega))
    hxidm3_ge2 hxidm2_ge_lam1 hdm1_ge

private lemma claim5_case5121_gt6 {n d lam : ℕ} (hd7 : 7 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (h1_eq : X ⟨1, by omega⟩ = lam) (hx2_ge : lam ≤ X ⟨2, by omega⟩)
    (hx3_ge : 3 ≤ X ⟨3, by omega⟩) (hx4_eq : X ⟨4, by omega⟩ = 2)
    (hdm1_ge : lam ≤ X ⟨d - 1, by omega⟩) : False := by
  obtain ⟨i2, i3, idm3, idm2, hi2_val, hi3_val, hidm3_val, hidm2_val⟩ :
      ∃ i2 i3 idm3 idm2 : Fin (d + 1),
        i2.val = 2 ∧ i3.val = 3 ∧ idm3.val = d - 3 ∧ idm2.val = d - 2 :=
    ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ⟨d - 3, by omega⟩, ⟨d - 2, by omega⟩, rfl, rfl, rfl, rfl⟩
  have hi2_eq : i2 = ⟨2, by omega⟩ := Fin.ext hi2_val
  have hi3_eq : i3 = ⟨3, by omega⟩ := Fin.ext hi3_val
  have hidm3_eq : idm3 = ⟨d - 3, by omega⟩ := Fin.ext hidm3_val
  have hidm2_eq : idm2 = ⟨d - 2, by omega⟩ := Fin.ext hidm2_val
  have hxi2_ge : lam ≤ X i2 := by rw [hi2_eq]; exact hx2_ge
  have hxi3_ge : 3 ≤ X i3 := by rw [hi3_eq]; exact hx3_ge
  have hxidm3_ge2 : 2 ≤ X idm3 := h_all2 idm3 (by omega) (by omega)
  have hxidm2_ge2 : 2 ≤ X idm2 := h_all2 idm2 (by omega) (by omega)
  have hxidm2_ge_lam1 : lam - 1 ≤ X idm2 := by
    have hb5 := hB.b5 ⟨d - 1, by omega⟩
    have hp : seqPrev X ⟨d - 1, by omega⟩ = X idm2 := by
      rw [seqPrev_of_pos _ (by simp; omega)]
      exact congrArg X (Fin.ext (by simp [hidm2_val]; omega))
    have hn : seqNext X ⟨d - 1, by omega⟩ = 1 := by
      rw [seqNext_of_lt _ (by simp; omega)]
      exact (Fin.ext (by simp; omega) : (⟨d - 1 + 1, _⟩ : Fin (d + 1)) = Fin.last d) ▸ hB.b6
    rw [hp, hn] at hb5; omega
  have hne23 : i2 ≠ i3 := Fin.ne_of_val_ne (by omega)
  have hne2m3 : i2 ≠ idm3 := Fin.ne_of_val_ne (by omega)
  have hne2m2 : i2 ≠ idm2 := Fin.ne_of_val_ne (by omega)
  have hne3m3 : i3 ≠ idm3 := Fin.ne_of_val_ne (by omega)
  have hne3m2 : i3 ≠ idm2 := Fin.ne_of_val_ne (by omega)
  have hnem3m2 : idm3 ≠ idm2 := Fin.ne_of_val_ne (by omega)
  obtain ⟨T, hT_def⟩ : ∃ T : Finset (Fin (d + 1)), T = {i2, i3, idm3, idm2} := ⟨_, rfl⟩
  have hmemT : ∀ k : Fin (d + 1),
      k ∈ T ↔ k.val = 2 ∨ k.val = 3 ∨ k.val = d - 3 ∨ k.val = d - 2 := by
    intro k
    simp only [hT_def, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      hi2_val, hi3_val, hidm3_val, hidm2_val]
  obtain ⟨X', hX'2, hX'3, hX'm3, hX'm2, hX'out⟩ :
      ∃ X' : Fin (d + 1) → ℕ,
        X' i2 = lam - 1 ∧ X' i3 = 2 ∧ X' idm3 = X idm3 + (X i3 - 2) ∧
        X' idm2 = X idm2 + (X i2 + 1 - lam) ∧ ∀ k ∉ T, X' k = X k := by
    refine ⟨fun k ↦
      if k = i2 then lam - 1
      else if k = i3 then 2
      else if k = idm3 then X idm3 + (X i3 - 2)
      else if k = idm2 then X idm2 + (X i2 + 1 - lam)
      else X k,
      by simp, by simp [hne23.symm], by simp [hne2m3.symm, hne3m3.symm],
      by simp [hne2m2.symm, hne3m2.symm, hnem3m2.symm], ?_⟩
    intro k hk
    simp only [hT_def, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  have hnotT : ∀ k : Fin (d + 1), k.val ≠ 2 → k.val ≠ 3 → k.val ≠ d - 3 → k.val ≠ d - 2 →
      X' k = X k := by
    intro k h2 h3 hm3 hm2
    exact hX'out k (by rw [hmemT]; push Not; exact ⟨h2, h3, hm3, hm2⟩)
  have hT_sum_X' : ∑ k ∈ T, X' k =
      (lam - 1) + 2 + (X idm3 + (X i3 - 2)) + (X idm2 + (X i2 + 1 - lam)) := by
    rw [hT_def, Finset.sum_insert (by simp [hne23, hne2m3, hne2m2]),
      Finset.sum_insert (by simp [hne3m3, hne3m2]),
      Finset.sum_pair hnem3m2, hX'2, hX'3, hX'm3, hX'm2]
    ring
  have hT_sum_X : ∑ k ∈ T, X k = X i2 + X i3 + X idm3 + X idm2 := by
    rw [hT_def, Finset.sum_insert (by simp [hne23, hne2m3, hne2m2]),
      Finset.sum_insert (by simp [hne3m3, hne3m2]),
      Finset.sum_pair hnem3m2]
    ring
  have hsum' : ∑ k : Fin (d + 1), X' k = n := by
    have h1 := Finset.sum_sdiff (Finset.subset_univ T) (f := X')
    have h2 := Finset.sum_sdiff (Finset.subset_univ T) (f := X)
    have hcongr : ∑ k ∈ Finset.univ \ T, X' k = ∑ k ∈ Finset.univ \ T, X k :=
      Finset.sum_congr rfl fun k hk ↦ hX'out k (Finset.mem_sdiff.mp hk).2
    have hb2 := hB.b2
    change ∑ k : Fin (d + 1), X' k = n
    rw [← h1, hcongr, hT_sum_X']
    rw [← h2, hT_sum_X] at hb2
    omega
  have hX'_ge2 : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → 2 ≤ X' k := by
    intro k hk0 hkd
    by_cases hk2 : k = i2
    · rw [hk2, hX'2]; omega
    · by_cases hk3 : k = i3
      · rw [hk3, hX'3]
      · by_cases hkm3 : k = idm3
        · rw [hkm3, hX'm3]; omega
        · by_cases hkm2 : k = idm2
          · rw [hkm2, hX'm2]; omega
          · rw [hX'out k (by
              simp only [hT_def, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hk2, hk3, hkm3, hkm2⟩)]
            exact h_all2 k hk0 hkd
  have hge_X_of_ge4 : ∀ r : Fin (d + 1), 4 ≤ r.val → X r ≤ X' r := by
    intro r hr4
    by_cases hkm3 : r = idm3
    · rw [hkm3, hX'm3]; omega
    · by_cases hkm2 : r = idm2
      · rw [hkm2, hX'm2]; omega
      · rw [hnotT r (by omega) (by omega)
          (fun h ↦ hkm3 (Fin.ext (h.trans hidm3_val.symm)))
          (fun h ↦ hkm2 (Fin.ext (h.trans hidm2_val.symm)))]
  have hB'_b4 : ∀ k : Fin d, lam ≤ X' k.castSucc * X' k.succ := by
    intro k
    have hk_lt := k.isLt
    by_cases hc0 : k.val = 0
    · have hcs : k.castSucc = 0 := Fin.ext hc0
      have hsu : k.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hc0])
      rw [hcs, hsu, hnotT 0 (by simp) (by simp) (by change 0 ≠ d - 3; omega)
          (by change 0 ≠ d - 2; omega),
        hnotT ⟨1, by omega⟩ (by simp) (by simp) (by change 1 ≠ d - 3; omega)
          (by change 1 ≠ d - 2; omega),
        hB.b1, h1_eq, one_mul]
    · by_cases hc1 : k.val = 1
      · have hcs : k.castSucc = ⟨1, by omega⟩ := Fin.ext hc1
        have hsu : k.succ = i2 := Fin.ext (by simp [hi2_val, hc1])
        rw [hcs, hsu, hnotT ⟨1, by omega⟩ (by simp) (by simp)
          (by change 1 ≠ d - 3; omega) (by change 1 ≠ d - 2; omega), h1_eq, hX'2]
        have := Nat.mul_le_mul (show 3 ≤ lam by omega) (show 2 ≤ lam - 1 by omega); omega
      · by_cases hc2 : k.val = 2
        · have hcs : k.castSucc = i2 := Fin.ext (by simp [hi2_val, hc2])
          have hsu : k.succ = i3 := Fin.ext (by simp [hi3_val, hc2])
          rw [hcs, hsu, hX'2, hX'3]; omega
        · by_cases hc3 : k.val = 3
          · have hcs : k.castSucc = i3 := Fin.ext (by simp [hi3_val, hc3])
            have hsu : k.succ = ⟨4, by omega⟩ := Fin.ext (by simp [hc3])
            rw [hcs, hsu, hX'3]
            have h4 := hX'_ge2 ⟨4, by omega⟩ (by simp) (by simp; omega)
            omega
          · have hcs4 : 4 ≤ k.castSucc.val := by simp only [Fin.val_castSucc]; omega
            have hsu4 : 4 ≤ k.succ.val := by simp only [Fin.val_succ]; omega
            exact le_trans (hB.b4 k) (Nat.mul_le_mul (hge_X_of_ge4 _ hcs4) (hge_X_of_ge4 _ hsu4))
  have hB'_b5 : ∀ k : Fin (d + 1), lam ≤ seqPrev X' k + seqNext X' k := by
    intro k
    have hk_lt := k.isLt
    by_cases hm0 : k.val = 0
    · have hp : seqPrev X' k = 0 := by have : k = 0 := Fin.ext hm0; rw [this, seqPrev_zero]
      have hn' : seqNext X' k = X' ⟨1, by omega⟩ := by
        rw [seqNext_of_lt _ (by omega)]
        exact congrArg X' (Fin.ext (by simp [hm0]))
      rw [hp, hn', hnotT ⟨1, by omega⟩ (by simp) (by simp) (by change 1 ≠ d - 3; omega)
        (by change 1 ≠ d - 2; omega), h1_eq, zero_add]
    · by_cases hm1 : k.val = 1
      · have hp : seqPrev X' k = 1 := by
          rw [seqPrev_of_pos _ (by omega)]
          exact (Fin.ext (by simp [hm1]) : (⟨k.val - 1, _⟩ : Fin (d + 1)) = 0) ▸
            (hnotT 0 (by simp) (by simp) (by change 0 ≠ d - 3; omega)
              (by change 0 ≠ d - 2; omega) ▸ hB.b1)
        have hn' : seqNext X' k = X' i2 := by
          rw [seqNext_of_lt _ (by omega)]
          exact congrArg X' (Fin.ext (by simp [hi2_val, hm1]))
        rw [hp, hn', hX'2]; omega
      · by_cases hm2 : k.val = 2
        · have hp : seqPrev X' k = lam := by
            rw [seqPrev_of_pos _ (by omega)]
            exact (Fin.ext (by simp [hm2]) : (⟨k.val - 1, _⟩ : Fin (d + 1)) = ⟨1, by omega⟩) ▸
              (hnotT ⟨1, by omega⟩ (by simp) (by simp) (by change 1 ≠ d - 3; omega)
                (by change 1 ≠ d - 2; omega) ▸ h1_eq)
          have hn' : seqNext X' k = X' i3 := by
            rw [seqNext_of_lt _ (by omega)]
            exact congrArg X' (Fin.ext (by simp [hi3_val, hm2]))
          rw [hp, hn', hX'3]; omega
        · by_cases hm3 : k.val = 3
          · have hp : seqPrev X' k = X' i2 := by
              rw [seqPrev_of_pos _ (by omega)]
              exact congrArg X' (Fin.ext (by simp [hi2_val, hm3]))
            have hn' : seqNext X' k = X' ⟨4, by omega⟩ := by
              rw [seqNext_of_lt _ (by omega)]
              exact congrArg X' (Fin.ext (by simp [hm3]))
            have h4 := hX'_ge2 ⟨4, by omega⟩ (by simp) (by simp; omega)
            rw [hp, hn', hX'2]; omega
          · by_cases hm4 : k.val = 4
            · have hp : seqPrev X' k = X' i3 := by
                rw [seqPrev_of_pos _ (by omega)]
                exact congrArg X' (Fin.ext (by simp [hi3_val, hm4]))
              have hn' : seqNext X' k = X' ⟨5, by omega⟩ := by
                rw [seqNext_of_lt _ (by omega)]
                exact congrArg X' (Fin.ext (by simp [hm4]))
              have h5 := hX'_ge2 ⟨5, by omega⟩ (by simp) (by simp; omega)
              rw [hp, hn', hX'3]; omega
            · have hp_ge : seqPrev X k ≤ seqPrev X' k := by
                rw [seqPrev_def, seqPrev_def]; split_ifs with h0
                · exact hge_X_of_ge4 _ (by change 4 ≤ k.val - 1; omega)
                · exact le_refl _
              have hn_ge : seqNext X k ≤ seqNext X' k := by
                rw [seqNext_def, seqNext_def]; split_ifs with hl
                · exact hge_X_of_ge4 _ (by change 4 ≤ k.val + 1; omega)
                · exact le_refl _
              have hb5 : lam ≤ seqPrev X k + seqNext X k := hB.b5 k
              omega
  have hB' : EdgeConnLayerSeq n d lam X' :=
    { b1 := by rw [hnotT 0 (by simp) (by simp) (by change 0 ≠ d - 3; omega)
        (by change 0 ≠ d - 2; omega), hB.b1]
      b2 := hsum'
      b3 := by
        intro r _ _ s _
        by_cases hs0 : s.val = 0
        · have : s = 0 := Fin.ext hs0
          rw [this, hnotT 0 (by simp) (by simp) (by change 0 ≠ d - 3; omega)
            (by change 0 ≠ d - 2; omega), hB.b1]; omega
        · by_cases hsd : s.val = d
          · have : s = Fin.last d := Fin.ext hsd
            rw [this, hnotT (Fin.last d) (by simp only [Fin.val_last]; omega)
              (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega)
              (by simp only [Fin.val_last]; omega), hB.b6]; omega
          · have := hX'_ge2 s (by omega) (by omega); omega
      b4 := hB'_b4
      b5 := hB'_b5
      b6 := by
        rw [hnotT (Fin.last d) (by simp only [Fin.val_last]; omega)
          (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega)
          (by simp only [Fin.val_last]; omega), hB.b6] }
  have hbeat : SeqBeats X' X := by
    have hg_lt : seqG X < seqG X' := by
      rw [seqG_def, seqG_def]
      have h1 := Finset.sum_sdiff (Finset.subset_univ T) (f := fun k : Fin (d + 1) ↦ k.val * X' k)
      have h2 := Finset.sum_sdiff (Finset.subset_univ T) (f := fun k : Fin (d + 1) ↦ k.val * X k)
      have hcongr : ∑ k ∈ Finset.univ \ T, k.val * X' k = ∑ k ∈ Finset.univ \ T, k.val * X k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hX'out k (Finset.mem_sdiff.mp hk).2]
      have hTS_X' : ∑ k ∈ T, k.val * X' k =
          2 * (lam - 1) + 3 * 2 + (d - 3) * (X idm3 + (X i3 - 2)) +
            (d - 2) * (X idm2 + (X i2 + 1 - lam)) := by
        rw [hT_def, Finset.sum_insert (by simp [hne23, hne2m3, hne2m2]),
          Finset.sum_insert (by simp [hne3m3, hne3m2]),
          Finset.sum_pair hnem3m2, hX'2, hX'3, hX'm3, hX'm2,
          hi2_val, hi3_val, hidm3_val, hidm2_val]
        ring
      have hTS_X : ∑ k ∈ T, k.val * X k =
          2 * X i2 + 3 * X i3 + (d - 3) * X idm3 + (d - 2) * X idm2 := by
        rw [hT_def, Finset.sum_insert (by simp [hne23, hne2m3, hne2m2]),
          Finset.sum_insert (by simp [hne3m3, hne3m2]),
          Finset.sum_pair hnem3m2, hi2_val, hi3_val, hidm3_val, hidm2_val]
        ring
      change ∑ k : Fin (d + 1), k.val * X k < ∑ k : Fin (d + 1), k.val * X' k
      rw [← h1, ← h2, hcongr, hTS_X, hTS_X']
      refine Nat.add_lt_add_left ?_ _
      have hd_z : (7 : ℤ) ≤ d := by exact_mod_cast hd7
      have hxi2_z : (lam : ℤ) ≤ X i2 := by exact_mod_cast hxi2_ge
      have hxi3_z : (3 : ℤ) ≤ X i3 := by exact_mod_cast hxi3_ge
      have hlam_z : (1 : ℤ) ≤ lam := by omega
      have hsub1 : lam ≤ X i2 + 1 := by omega
      zify [hsub1, show 1 ≤ lam by omega, show 2 ≤ X i3 by omega,
        show 3 ≤ d by omega, show 2 ≤ d by omega]
      nlinarith only [hd_z, hxi2_z, hxi3_z, hlam_z]
    have hf_le : seqF X ≤ seqF X' := by
      by_cases hd7_eq : d = 7
      · subst hd7_eq
        obtain ⟨S, hS_def⟩ : ∃ S : Finset (Fin 7),
            S = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} :=
          ⟨_, rfl⟩
        have hf_out : ∀ k ∈ Finset.univ \ S,
            X' k.castSucc * X' k.succ = X k.castSucc * X k.succ := by
          intro k hk
          have hnotS : k ∉ S := (Finset.mem_sdiff.mp hk).2
          have hk1 : k.val ≠ 1 := fun h ↦ hnotS (by
            have : k = ⟨1, by omega⟩ := Fin.ext h
            simp [hS_def, this])
          have hk2 : k.val ≠ 2 := fun h ↦ hnotS (by
            have : k = ⟨2, by omega⟩ := Fin.ext h
            simp [hS_def, this])
          have hk3 : k.val ≠ 3 := fun h ↦ hnotS (by
            have : k = ⟨3, by omega⟩ := Fin.ext h
            simp [hS_def, this])
          have hk4 : k.val ≠ 4 := fun h ↦ hnotS (by
            have : k = ⟨4, by omega⟩ := Fin.ext h
            simp [hS_def, this])
          have hk5 : k.val ≠ 5 := fun h ↦ hnotS (by
            have : k = ⟨5, by omega⟩ := Fin.ext h
            simp [hS_def, this])
          rw [hnotT k.castSucc (by simp only [Fin.val_castSucc]; omega)
              (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)
              (by simp only [Fin.val_castSucc]; omega),
            hnotT k.succ (by simp only [Fin.val_succ]; omega)
              (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
              (by simp only [Fin.val_succ]; omega)]
        have hidm3_4 : idm3 = ⟨4, by omega⟩ := Fin.ext (by simp [hidm3_val])
        have hidm2_5 : idm2 = ⟨5, by omega⟩ := Fin.ext (by simp [hidm2_val])
        have hx4_idm3 : X idm3 = 2 := by rw [hidm3_4]; exact hx4_eq
        have hfS_X : ∑ k ∈ S, X k.castSucc * X k.succ =
            lam * X i2 + X i2 * X i3 + X i3 * 2 + 2 * X idm2 + X idm2 * X ⟨6, by omega⟩ := by
          rw [hS_def, sum_fin5_adj le_rfl X, ← hi2_eq, ← hi3_eq, ← hidm3_4, ← hidm2_5,
            h1_eq, hx4_idm3]
        have hfS_X' : ∑ k ∈ S, X' k.castSucc * X' k.succ =
            lam * (lam - 1) + (lam - 1) * 2 + 2 * X i3 +
              X i3 * (X idm2 + (X i2 + 1 - lam)) +
              (X idm2 + (X i2 + 1 - lam)) * X ⟨6, by omega⟩ := by
          rw [hS_def, sum_fin5_adj le_rfl X', ← hi2_eq, ← hi3_eq, ← hidm3_4, ← hidm2_5,
            hnotT ⟨1, by omega⟩ (by simp) (by simp) (by simp) (by simp),
            hnotT ⟨6, by omega⟩ (by simp) (by simp) (by simp) (by simp),
            h1_eq, hX'2, hX'3, hX'm3, hX'm2, hx4_idm3, Nat.add_sub_of_le (by omega)]
        rw [seqF_def, seqF_def]
        have h1 := Finset.sum_sdiff (Finset.subset_univ S)
          (f := fun k : Fin 7 ↦ X' k.castSucc * X' k.succ)
        have h2 := Finset.sum_sdiff (Finset.subset_univ S)
          (f := fun k : Fin 7 ↦ X k.castSucc * X k.succ)
        have hcongr : ∑ k ∈ Finset.univ \ S, X' k.castSucc * X' k.succ =
            ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ :=
          Finset.sum_congr rfl hf_out
        rw [← h1, ← h2, hcongr, hfS_X, hfS_X']
        exact Nat.add_le_add_left
          (hf_tail_le_d7 lam (X i2) (X i3) (X idm2) (X ⟨6, by omega⟩)
            (by omega) hxi2_ge (by omega) hxidm2_ge_lam1 hdm1_ge) _
      · exact claim5_gt6_hf_ge8 (by omega) hlam hB h_all2 hi2_eq hi3_eq hidm3_eq hidm2_eq
          h1_eq hx4_eq hxi2_ge hxi3_ge hxidm3_ge2 hxidm2_ge_lam1 hdm1_ge
          hX'2 hX'3 hX'm3 hX'm2 hnotT
    by_cases heq : seqF X' = seqF X
    · right; exact ⟨heq.symm, hg_lt⟩
    · left; omega
  exact hnot X' hB' hX'_ge2 hbeat

/-- Helper for Case 5.1.2.1: when `X 2 ≥ lam`, `X 3 ≥ 3`, and `X 4 = 2`, swapping excess mass
from `(2, 3)` into `(d - 2, d - 3)` (or `(2, 4)` when `d = 6`) beats `X`. -/
lemma claim5_case5121 {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (h1_eq : X ⟨1, by omega⟩ = lam) (hx2_ge : lam ≤ X ⟨2, by omega⟩)
    (hx3_ge : 3 ≤ X ⟨3, by omega⟩) (hx4_eq : X ⟨4, by omega⟩ = 2) : False := by
  have hdm1_ge : lam ≤ X ⟨d - 1, by omega⟩ := by
    have hb4 := hB.b4 ⟨d - 1, by omega⟩
    have hc : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
    have hs : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
    rw [hc, hs, hB.b6, mul_one] at hb4; exact hb4
  by_cases hd6 : d = 6
  · subst hd6
    let i2 : Fin 7 := ⟨2, by omega⟩
    let i4 : Fin 7 := ⟨4, by omega⟩
    have h24 : i2 ≠ i4 := Fin.ne_of_val_ne (by simp [i2, i4])
    have hxi2_ge : lam ≤ X i2 := hx2_ge
    have hB' : EdgeConnLayerSeq n 6 lam (shiftOne X i2 i4) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp [i2]) (by simp [i2])
        (by simp [i4]) (by simp [i4]) h24 (by omega) ?_ ?_ ?_ ?_
      · have heq : (⟨i2.val - 1, by simp [i2]⟩ : Fin 7) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [i2])
        rw [heq, h1_eq]
        have := Nat.mul_le_mul (show 3 ≤ lam by omega) (show 2 ≤ X i2 - 1 by omega); omega
      · have heq : (⟨i2.val + 1, by simp [i2]⟩ : Fin 7) = ⟨3, by omega⟩ :=
          Fin.ext (by simp [i2])
        rw [heq]
        have := Nat.mul_le_mul (show 2 ≤ X i2 - 1 by omega) hx3_ge; omega
      · intro h0
        have heq : (⟨i2.val - 2, by simp [i2]⟩ : Fin 7) = 0 := Fin.ext (by simp [i2])
        rw [heq, hB.b1]; omega
      · intro h2'
        have heq : (⟨i2.val + 2, h2'⟩ : Fin 7) = i4 := Fin.ext (by simp [i2, i4])
        rw [heq, shiftOne_apply_target X h24]
        have : X i4 = 2 := hx4_eq
        omega
    have hbeat : SeqBeats (shiftOne X i2 i4) X := by
      refine seqBeats_shiftOne_of_le_and_lt h24 (by omega) (by simp [i2, i4]) ?_
      have hp1 : seqPrev X i2 = lam := by
        rw [seqPrev_of_pos _ (by simp [i2])]; exact h1_eq
      have hn1 : seqNext X i2 = X ⟨3, by omega⟩ := seqNext_of_lt _ (by simp [i2])
      have hp2 : seqPrev (shiftOne X i2 i4) i4 = X ⟨3, by omega⟩ :=
        seqPrev_shiftOne_of_pos_of_ne X (by simp [i4]) (by simp [i2, i4]) (by simp [i4])
      have hn2 : seqNext (shiftOne X i2 i4) i4 = X ⟨5, by omega⟩ :=
        seqNext_shiftOne_of_lt_of_ne X (by simp [i4]) (by simp [i2, i4]) (by simp [i4])
      have h5_ge : lam ≤ X ⟨5, by omega⟩ := hdm1_ge
      simp only [hp1, hn1, hp2, hn2] at *; omega
    exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
  · exact claim5_case5121_gt6 (by omega) hlam hB h_all2 hnot
      h1_eq hx2_ge hx3_ge hx4_eq hdm1_ge

/-- **Claim 5** (repaired under no interior layer of size `1`): If `\lambda \in \{3, 4\}` and
`2 ≤ X j` for all `0 < j.val < d`, then `(X 0, X 1, X 2) = (1, lam, lam - 1)`. -/
lemma claim5_prefix {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X) :
    X 0 = 1 ∧ X ⟨1, by omega⟩ = lam ∧ X ⟨2, by omega⟩ = lam - 1 := by
  have h1_eq : X ⟨1, by omega⟩ = lam :=
    claim1_eq_lam_noInteriorOne hd (by omega) hB h_all2 hnot (by simp) (by simp; omega) hB.b1
  have h2_ge : lam - 1 ≤ X ⟨2, by omega⟩ := by
    have hb5 := hB.b5 ⟨1, by omega⟩
    have hp : seqPrev X ⟨1, by omega⟩ = 1 := by
      rw [seqPrev_of_pos _ (by simp)]; exact hB.b1
    have hn' : seqNext X ⟨1, by omega⟩ = X ⟨2, by omega⟩ := seqNext_of_lt _ (by simp; omega)
    rw [hp, hn'] at hb5; omega
  refine ⟨hB.b1, h1_eq, ?_⟩
  by_contra hne2
  have hx2_ge : lam ≤ X ⟨2, by omega⟩ := by omega
  have hdm1_ge : lam ≤ X ⟨d - 1, by omega⟩ := by
    have hb4 := hB.b4 ⟨d - 1, by omega⟩
    have hc : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
    have hs : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
    rw [hc, hs, hB.b6, mul_one] at hb4; exact hb4
  by_cases hx3_eq2 : X ⟨3, by omega⟩ = 2
  · -- Case 5.1.1: `X 3 = 2`
    have hex_j : ∃ j : Fin d, 3 ≤ j.val ∧
        (∀ r : Fin (d + 1), 3 ≤ r.val → r.val ≤ j.val → X r = 2) ∧
        3 ≤ X j.succ := by
      have hup : ∀ (m s : ℕ) (hs : s + 1 < d), 3 ≤ s → d - 1 - s = m →
          (∀ r : Fin (d + 1), 3 ≤ r.val → r.val ≤ s → X r = 2) →
          ∃ j : Fin d, 3 ≤ j.val ∧
            (∀ r : Fin (d + 1), 3 ≤ r.val → r.val ≤ j.val → X r = 2) ∧
            3 ≤ X j.succ := by
        intro m
        induction m with
        | zero =>
          intro s hs h3 hm hr
          have hdm1_eq : (⟨s, by omega⟩ : Fin d).succ = ⟨d - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          refine ⟨⟨s, by omega⟩, h3, hr, ?_⟩
          rw [hdm1_eq]; have := hdm1_ge; omega
        | succ m ihm =>
          intro s hs h3 hm hr
          by_cases hnext3 : 3 ≤ X (⟨s, by omega⟩ : Fin d).succ
          · exact ⟨⟨s, by omega⟩, h3, hr, hnext3⟩
          · have hs1_lt : s + 1 < d - 1 := by
              by_contra hge
              have hdm1_eq : (⟨s, by omega⟩ : Fin d).succ = ⟨d - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hdm1_eq] at hnext3; have := hdm1_ge; omega
            have hr' : ∀ r : Fin (d + 1), 3 ≤ r.val → r.val ≤ s + 1 → X r = 2 := by
              intro r hr1 hr2
              by_cases heq : r.val = s + 1
              · have hr_eq : r = (⟨s, by omega⟩ : Fin d).succ := Fin.ext (by simp [heq])
                have hge2 := h_all2 r (by omega) (by omega)
                rw [hr_eq] at hge2 ⊢; omega
              · exact hr r hr1 (by omega)
            exact ihm (s + 1) (by omega) (by omega) (by omega) hr'
      refine hup (d - 1 - 3) 3 (by omega) le_rfl rfl fun r hr1 hr2 ↦ ?_
      have : r = ⟨3, by omega⟩ := Fin.ext (by simp; omega)
      rw [this, hx3_eq2]
    obtain ⟨j, hj3, hj_eq2, hj1_ge3⟩ := hex_j
    have hj2 : j.val + 2 ≤ d := by
      by_contra hge
      have hlast : j.succ = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
      rw [hlast, hB.b6] at hj1_ge3; omega
    let i2 : Fin (d + 1) := ⟨2, by omega⟩
    have hxi2_ge : lam ≤ X i2 := hx2_ge
    by_cases hj4 : j.val + 4 ≤ d
    · have hc3 := claim3_prop hd hlam hB h_all2 hnot (i := ⟨j.val, by omega⟩) hj4
        (hj_eq2 ⟨j.val, by omega⟩ (by simp; omega) (by simp)) hj1_ge3
      dsimp only at hc3
      let q : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have h2q : i2 ≠ q := Fin.ne_of_val_ne (by simp [i2, q]; omega)
      have hB' : EdgeConnLayerSeq n d lam (shiftOne X i2 q) := by
        refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp [i2]) (by simp [i2]; omega)
          (by simp [q]) (by simp [q]; omega) h2q (by omega) ?_ ?_ ?_ ?_
        · have heq : (⟨i2.val - 1, by simp [i2]; omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [i2])
          rw [heq, h1_eq]
          have := Nat.mul_le_mul (show 3 ≤ lam by omega) (show 2 ≤ X i2 - 1 by omega); omega
        · have heq : (⟨i2.val + 1, by simp [i2]; omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ :=
            Fin.ext (by simp [i2])
          rw [heq, hx3_eq2]; omega
        · intro h0
          have heq : (⟨i2.val - 2, by simp [i2]⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [i2])
          rw [heq, hB.b1]; omega
        · intro h2'
          have heq : (⟨i2.val + 2, h2'⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := Fin.ext (by simp [i2])
          rw [heq]
          by_cases h4q : (⟨4, by omega⟩ : Fin (d + 1)) = q
          · rw [h4q, shiftOne_apply_target X h2q]; omega
          · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp [i2])) h4q]
            have := h_all2 ⟨4, by omega⟩ (by simp) (by simp; omega); omega
      have hbeat : SeqBeats (shiftOne X i2 q) X := by
        refine seqBeats_shiftOne_of_le_and_lt h2q (by omega) (by simp [i2, q]; omega) ?_
        have hp1 : seqPrev X i2 = lam := by
          rw [seqPrev_of_pos _ (by simp [i2])]; exact h1_eq
        have hn1 : seqNext X i2 = 2 := by
          rw [seqNext_of_lt _ (by simp [i2]; omega)]; exact hx3_eq2
        have hp2 : seqPrev (shiftOne X i2 q) q = 2 := by
          have hq1 : (⟨q.val - 1, by simp [q]⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ :=
            Fin.ext (by simp [q])
          rw [seqPrev_shiftOne_of_pos_of_ne X (by simp [q]) (by simp [i2, q]; omega)
            (by simp [q]), hq1, hj_eq2 ⟨j.val, by omega⟩ (by simp; omega) (by simp)]
        have hn2 : seqNext (shiftOne X i2 q) q = X ⟨j.val + 2, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by simp [q]; omega) (by simp [i2, q]; omega)
            (by dsimp [q]; omega)
        have hq_ge2 : 2 ≤ X q := h_all2 q (by simp [q]) (by simp [q]; omega)
        have hstep : X q + (lam - 2) ≤ seqNext (shiftOne X i2 q) q := by
          rw [hn2]; exact hc3.1
        rw [hp1, hn1, hp2]; omega
      exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
    · -- `j.val ∈ {d - 2, d - 3}`, so `X (d - 3) = 2` and `lam ≤ X (d - 1)`
      have hdm3_eq2 : X ⟨d - 3, by omega⟩ = 2 :=
        hj_eq2 ⟨d - 3, by omega⟩ (by simp; omega) (by simp; omega)
      let q : Fin (d + 1) := ⟨d - 2, by omega⟩
      have h2q : i2 ≠ q := Fin.ne_of_val_ne (by simp [i2, q]; omega)
      have hB' : EdgeConnLayerSeq n d lam (shiftOne X i2 q) := by
        refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp [i2]) (by simp [i2]; omega)
          (by simp [q]; omega) (by simp [q]; omega) h2q (by omega) ?_ ?_ ?_ ?_
        · have heq : (⟨i2.val - 1, by simp [i2]; omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [i2])
          rw [heq, h1_eq]
          have := Nat.mul_le_mul (show 3 ≤ lam by omega) (show 2 ≤ X i2 - 1 by omega); omega
        · have heq : (⟨i2.val + 1, by simp [i2]; omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ :=
            Fin.ext (by simp [i2])
          rw [heq, hx3_eq2]; omega
        · intro h0
          have heq : (⟨i2.val - 2, by simp [i2]⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [i2])
          rw [heq, hB.b1]; omega
        · intro h2'
          have heq : (⟨i2.val + 2, h2'⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := Fin.ext (by simp [i2])
          rw [heq]
          by_cases h4q : (⟨4, by omega⟩ : Fin (d + 1)) = q
          · rw [h4q, shiftOne_apply_target X h2q]; omega
          · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp [i2])) h4q]
            have := h_all2 ⟨4, by omega⟩ (by simp) (by simp; omega); omega
      have hbeat : SeqBeats (shiftOne X i2 q) X := by
        refine seqBeats_shiftOne_of_le_and_lt h2q (by omega) (by simp [i2, q]; omega) ?_
        have hp1 : seqPrev X i2 = lam := by
          rw [seqPrev_of_pos _ (by simp [i2])]; exact h1_eq
        have hn1 : seqNext X i2 = 2 := by
          rw [seqNext_of_lt _ (by simp [i2]; omega)]; exact hx3_eq2
        have hp2 : seqPrev (shiftOne X i2 q) q = 2 := by
          have hq1 : (⟨q.val - 1, by simp [q]; omega⟩ : Fin (d + 1)) = ⟨d - 3, by omega⟩ :=
            Fin.ext (by simp [q]; omega)
          rw [seqPrev_shiftOne_of_pos_of_ne X (by simp [q]; omega) (by simp [i2, q]; omega)
            (by simp [q]; omega), hq1, hdm3_eq2]
        have hn2 : seqNext (shiftOne X i2 q) q = X ⟨d - 1, by omega⟩ := by
          rw [seqNext_shiftOne_of_lt_of_ne X (by simp [q]; omega) (by simp [i2, q]; omega)
            (by dsimp [q]; omega)]
          exact congrArg X (Fin.ext (by simp [q]; omega))
        rw [hp1, hn1, hp2, hn2]; dsimp only [i2, q] at *; omega
      exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
  · -- Case 5.1.2: `3 ≤ X 3`
    have hx3_ge3 : 3 ≤ X ⟨3, by omega⟩ := by
      have := h_all2 ⟨3, by omega⟩ (by simp) (by simp; omega); omega
    by_cases hx4_eq2 : X ⟨4, by omega⟩ = 2
    · exact claim5_case5121 hd hlam hB h_all2 hnot h1_eq hx2_ge hx3_ge3 hx4_eq2
    · have hx4_ge3 : 3 ≤ X ⟨4, by omega⟩ := by
        have := h_all2 ⟨4, by omega⟩ (by simp) (by simp; omega); omega
      have hx5_ge2 : 2 ≤ X ⟨5, by omega⟩ := h_all2 ⟨5, by omega⟩ (by simp) (by simp; omega)
      let i2 : Fin (d + 1) := ⟨2, by omega⟩
      let i4 : Fin (d + 1) := ⟨4, by omega⟩
      have hi2_val : i2.val = 2 := rfl
      have hi4_val : i4.val = 4 := rfl
      have hxi2_eq : X i2 = X ⟨2, by omega⟩ := rfl
      have hxi4_eq : X i4 = X ⟨4, by omega⟩ := rfl
      -- Substep: `lam ≤ X 5`
      have hx5_ge_lam : lam ≤ X ⟨5, by omega⟩ := by
        by_contra hlt5
        have h42 : i4 ≠ i2 := Fin.ne_of_val_ne (by omega)
        have hB' : EdgeConnLayerSeq n d lam (shiftOne X i4 i2) := by
          refine edgeConnLayerSeq_shiftOne (by omega) hB (by omega) (by omega)
            (by omega) (by omega) h42 (by omega) ?_ ?_ ?_ ?_
          · have heq : (⟨i4.val - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ :=
              Fin.ext (by simp [hi4_val])
            rw [heq]
            have := Nat.mul_le_mul hx3_ge3 (show 2 ≤ X i4 - 1 by omega); omega
          · have heq : (⟨i4.val + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ :=
              Fin.ext (by simp [hi4_val])
            rw [heq]
            have := Nat.mul_le_mul (show 2 ≤ X i4 - 1 by omega) hx5_ge2; omega
          · intro h0
            have heq : (⟨i4.val - 2, by omega⟩ : Fin (d + 1)) = i2 :=
              Fin.ext (by simp [hi2_val, hi4_val])
            rw [heq]; omega
          · intro h2'
            have heq : (⟨i4.val + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ :=
              Fin.ext (by simp [hi4_val])
            rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp [hi4_val]))
              (Fin.ne_of_val_ne (by simp [hi2_val]))]
            have hb4_5 := hB.b4 ⟨5, by omega⟩
            have hc5 : (⟨5, by omega⟩ : Fin d).castSucc = ⟨5, by omega⟩ := rfl
            have hs5 : (⟨5, by omega⟩ : Fin d).succ = ⟨6, by omega⟩ := rfl
            rw [hc5, hs5] at hb4_5
            have hx6_ge2 : 2 ≤ X ⟨6, by omega⟩ := by
              nlinarith [show X ⟨5, by omega⟩ ≤ 3 by omega, show 3 ≤ lam by omega]
            omega
        have hbeat : SeqBeats (shiftOne X i4 i2) X := by
          refine seqBeats_shiftOne_of_lt h42 (by omega) ?_
          have hp1 : seqPrev X i4 = X ⟨3, by omega⟩ := by
            rw [seqPrev_of_pos _ (by omega)]; exact congrArg X (Fin.ext (by simp [hi4_val]))
          have hn1 : seqNext X i4 = X ⟨5, by omega⟩ := seqNext_of_lt _ (by omega)
          have hp2 : seqPrev (shiftOne X i4 i2) i2 = lam := by
            have hi2_1 : (⟨i2.val - 1, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ :=
              Fin.ext (by simp [hi2_val])
            rw [seqPrev_shiftOne_of_pos_of_ne X (by omega) (by simp [hi2_val, hi4_val])
              (by simp [hi2_val]), hi2_1, h1_eq]
          have hn2 : seqNext (shiftOne X i4 i2) i2 = X ⟨3, by omega⟩ :=
            seqNext_shiftOne_of_lt_of_ne X (by omega) (by simp [hi2_val, hi4_val])
              (by simp [hi2_val])
          rw [hp1, hn1, hp2, hn2]; omega
        exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
      have h24 : i2 ≠ i4 := Fin.ne_of_val_ne (by omega)
      have hB' : EdgeConnLayerSeq n d lam (shiftOne X i2 i4) := by
        refine edgeConnLayerSeq_shiftOne (by omega) hB (by omega) (by omega)
          (by omega) (by omega) h24 (by omega) ?_ ?_ ?_ ?_
        · have heq : (⟨i2.val - 1, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [hi2_val])
          rw [heq, h1_eq]
          have := Nat.mul_le_mul (show 3 ≤ lam by omega) (show 2 ≤ X i2 - 1 by omega); omega
        · have heq : (⟨i2.val + 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ :=
            Fin.ext (by simp [hi2_val])
          rw [heq]
          have := Nat.mul_le_mul (show 2 ≤ X i2 - 1 by omega) hx3_ge3; omega
        · intro h0
          have heq : (⟨i2.val - 2, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [hi2_val])
          rw [heq, hB.b1]; omega
        · intro h2'
          have heq : (⟨i2.val + 2, h2'⟩ : Fin (d + 1)) = i4 := Fin.ext (by simp [hi2_val, hi4_val])
          rw [heq, shiftOne_apply_target X h24]; omega
      have hbeat : SeqBeats (shiftOne X i2 i4) X := by
        refine seqBeats_shiftOne_of_le_and_lt h24 (by omega) (by omega) ?_
        have hp1 : seqPrev X i2 = lam := by
          rw [seqPrev_of_pos _ (by simp [i2])]; exact h1_eq
        have hn1 : seqNext X i2 = X ⟨3, by omega⟩ := seqNext_of_lt _ (by simp [i2]; omega)
        have hp2 : seqPrev (shiftOne X i2 i4) i4 = X ⟨3, by omega⟩ :=
          seqPrev_shiftOne_of_pos_of_ne X (by simp [i4]) (by simp [i2, i4]) (by simp [i4])
        have hn2 : seqNext (shiftOne X i2 i4) i4 = X ⟨5, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by simp [i4]; omega) (by simp [i2, i4])
            (by dsimp [i4]; omega)
        rw [hp1, hn1, hp2, hn2]; omega
      exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by dsimp [i2]; omega)) hbeat

end Papers.arxiv_2509_01825
