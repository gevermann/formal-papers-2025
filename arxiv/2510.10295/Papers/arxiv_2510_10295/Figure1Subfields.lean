module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.CoherentFieldTower
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Figure 1 Subfield Degrees, Pairwise Distinctness, and TikZ Erratum Disproof

This module completes the analysis of the Figure 1 subfield lattice (`Hcf-2p.tex:186–215`)
constructed in `Papers.«arxiv-2510.10295».CoherentFieldTower`:
* Degree $4$ over $\mathbb{Q}$ for `alphaConjSubfield`, `betaSubfield`
  ($\mathbb{Q}(\sqrt{p}, \sqrt{2(e + \sqrt{p})})$), and `betaConjSubfield`
  ($\mathbb{Q}(\sqrt{p}, \sqrt{2(e - \sqrt{p})})$), complementing `finrank_genusField2p` and
  `finrank_alphaSubfield`.
* `figure1_quarticSubfields_pairwise_ne`: pairwise distinctness of all five quartic intermediate
  fields in Figure 1 ($k_{\mathrm{gen}}$, $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha})$,
  $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha'})$, $\mathbb{Q}(\sqrt{p}, \sqrt{\beta})$, and
  $\mathbb{Q}(\sqrt{p}, \sqrt{\beta'})$).
* `finrank_adjoin_sqrtPrime_sqrtAlpha_eq_eight`: proof that adjoining $\sqrt{\alpha}$ to
  $\mathbb{Q}(\sqrt{p})$ produces the full degree-$8$ field $K$ rather than a quartic subfield,
  documenting the swapped TikZ node identifiers `(E)` and `(F)` in `Hcf-2p.tex:190–215`.

## Main declarations

* `finrank_alphaConjSubfield`, `finrank_betaSubfield`, `finrank_betaConjSubfield`
* `finrank_adjoin_sqrtPrime_sqrtAlpha_eq_eight`
* `figure1_quarticSubfields_pairwise_ne`

## Source correspondence

* `Hcf-2p.tex`: Section 1, Figure 1 (`L186–215`).

## Formalization notes

See `README.md#formalization-notes` (§5) for the Figure 1 TikZ node-ID swap, undefined
$\beta, \beta'$, and caption notation $L$ vs. $K$.
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField NumberField

private lemma not_isSquare_two_rat_loc : ¬ IsSquare (2 : ℚ) :=
  not_isSquare_intCast_of_squarefree_of_ne_one
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree (by decide)

private lemma not_isSquare_prime_rat_loc {p : ℕ} (hp : p.Prime) : ¬ IsSquare ((p : ℤ) : ℚ) :=
  not_isSquare_intCast_of_squarefree_of_ne_one
    (Nat.prime_iff_prime_int.mp hp).squarefree (by exact_mod_cast hp.ne_one)

private lemma sqrtAlphaConjC_eq_neg_f (e f : ℤ) : sqrtAlphaConjC e f = sqrtAlphaC e (-f) := by
  have hr : alphaConjReal e f = alphaReal e (-f) := by
    rw [alphaConjReal_def, alphaReal_def]; push_cast; ring
  rw [sqrtAlphaConjC_def, sqrtAlphaC_def, hr]

private lemma alphaConjSubfield_eq_alphaSubfield (e f : ℤ) :
    alphaConjSubfield e f = alphaSubfield e (-f) := by
  rw [alphaConjSubfield_def, alphaSubfield_def, sqrtAlphaConjC_eq_neg_f]

/-- Degree $[\mathbb{Q}(\sqrt{2}, \sqrt{\alpha'}) : \mathbb{Q}] = 4$ for a prime
$p = e^2 - 2f^2$. -/
theorem finrank_alphaConjSubfield {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank ℚ (alphaConjSubfield e f) = 4 := by
  rw [alphaConjSubfield_eq_alphaSubfield]
  exact finrank_alphaSubfield hp (e := e) (f := -f) (by rw [neg_sq]; exact hef)

private lemma notMem_sqrtPrimeField_two_mul_e_pm {p : ℕ} (hp : p.Prime)
    {e f s : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hs : s = 1 ∨ s = -1) :
    cSqrtReal (2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p)) ∉ sqrtPrimeField p := by
  intro hmem
  set γ : ℂ := cSqrtReal (2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p))
  have hpsq : (sqrtPrimeC p) ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rw [sqrtPrimeC_sq]; exact (⊥ : IntermediateField ℚ ℂ).natCast_mem p
  rw [sqrtPrimeField_def, ← bot_sup_eq (IntermediateField.adjoin ℚ {sqrtPrimeC p}),
    TauCeti.IntermediateField.mem_sup_adjoin_sq hpsq] at hmem
  obtain ⟨aC, bC, ha, hb, heq⟩ := hmem
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp ha
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hb
  have hγsq : γ ^ 2 = 2 * ((e : ℂ) + (s : ℂ) * sqrtPrimeC p) := by
    rw [cSqrtReal_sq, sqrtPrimeC_def]; push_cast; ring
  have hdiff : algebraMap ℚ ℂ (a ^ 2 + (p : ℚ) * b ^ 2 - 2 * (e : ℚ)) +
      algebraMap ℚ ℂ (2 * a * b - 2 * (s : ℚ)) * sqrtPrimeC p = 0 := by
    rw [heq] at hγsq
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_natCast, map_intCast]
    linear_combination hγsq - (algebraMap ℚ ℂ b) ^ 2 * sqrtPrimeC_sq p
  have hbot : sqrtPrimeC p ∉ (⊥ : IntermediateField ℚ ℂ) := by
    rw [IntermediateField.mem_bot]; rintro ⟨q, hq⟩
    exact not_isSquare_prime_rat_loc hp ⟨q, (algebraMap ℚ ℂ).injective
      (by rw [map_mul, hq, ← sq, sqrtPrimeC_sq]; norm_cast)⟩
  have hba : 2 * a * b - 2 * (s : ℚ) = 0 := by
    by_contra hne
    have hneC := (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr hne
    have heqP : sqrtPrimeC p =
        algebraMap ℚ ℂ (-(a ^ 2 + (p : ℚ) * b ^ 2 - 2 * (e : ℚ)) / (2 * a * b - 2 * s)) := by
      rw [map_div₀, map_neg, eq_div_iff hneC]; linear_combination hdiff
    exact hbot (heqP ▸ IntermediateField.algebraMap_mem _ _)
  have ha0 : a ^ 2 + (p : ℚ) * b ^ 2 - 2 * (e : ℚ) = 0 := by
    rw [hba, map_zero, zero_mul, add_zero] at hdiff
    exact (map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp hdiff
  have ha1 : a ^ 2 + (p : ℚ) * b ^ 2 = 2 * (e : ℚ) := by linarith
  have hs2 : (s : ℚ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2sq : (a ^ 2 - (p : ℚ) * b ^ 2) ^ 2 = 2 * (2 * (f : ℚ)) ^ 2 := by
    have hefQ : (p : ℚ) = (e : ℚ) ^ 2 - 2 * (f : ℚ) ^ 2 := by exact_mod_cast hef
    have hab : a * b = (s : ℚ) := by linarith
    calc (a ^ 2 - (p : ℚ) * b ^ 2) ^ 2
        = (a ^ 2 + (p : ℚ) * b ^ 2) ^ 2 - 4 * (p : ℚ) * (a * b) ^ 2 := by ring
      _ = (2 * (e : ℚ)) ^ 2 - 4 * (p : ℚ) * 1 := by rw [ha1, hab, hs2]
      _ = 2 * (2 * (f : ℚ)) ^ 2 := by rw [hefQ]; ring
  have hf2 : 2 * (f : ℚ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (f_ne_zero_of_pell hp hef))
  exact not_isSquare_two_rat_loc
    ⟨(a ^ 2 - (p : ℚ) * b ^ 2) / (2 * (f : ℚ)), by
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hf2), ← h2sq]⟩

private lemma finrank_beta_aux {p : ℕ} (hp : p.Prime)
    {e f s : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hs : s = 1 ∨ s = -1) :
    Module.finrank ℚ
      (IntermediateField.adjoin ℚ
        {sqrtPrimeC p, cSqrtReal (2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p))}) = 4 := by
  set γ : ℂ := cSqrtReal (2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p))
  have heq : IntermediateField.adjoin ℚ {sqrtPrimeC p, γ} =
      sqrtPrimeField p ⊔ IntermediateField.adjoin ℚ {γ} := by
    rw [sqrtPrimeField_def, ← IntermediateField.adjoin_union]; congr 1
  have hx2 : γ ^ 2 ∈ sqrtPrimeField p := by
    rw [cSqrtReal_sq]
    have heqC : ((2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p) : ℝ) : ℂ) =
        2 * ((e : ℂ) + (s : ℂ) * sqrtPrimeC p) := by rw [sqrtPrimeC_def]; push_cast; ring
    rw [heqC]
    refine mul_mem (IntermediateField.natCast_mem (sqrtPrimeField p) 2)
      (add_mem ((sqrtPrimeField p).intCast_mem e)
        (mul_mem ((sqrtPrimeField p).intCast_mem s) ?_))
    rw [sqrtPrimeField_def]; exact subset_adjoin ℚ _ (by simp)
  rw [heq, (sqrtPrimeField p).finrank_sup_adjoin_simple_eq_mul_two hx2
    (notMem_sqrtPrimeField_two_mul_e_pm hp hef hs), finrank_sqrtPrimeField hp]

/-- Degree $[\mathbb{Q}(\sqrt{p}, \sqrt{2(e + \sqrt{p})}) : \mathbb{Q}] = 4$ for a prime
$p = e^2 - 2f^2$. -/
theorem finrank_betaSubfield {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank ℚ (betaSubfield p e) = 4 := by
  have hr : (e : ℝ) + Real.sqrt p = (e : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt p := by push_cast; ring
  rw [betaSubfield_def, hr]
  exact finrank_beta_aux hp hef (s := 1) (Or.inl rfl)

/-- Degree $[\mathbb{Q}(\sqrt{p}, \sqrt{2(e - \sqrt{p})}) : \mathbb{Q}] = 4$ for a prime
$p = e^2 - 2f^2$. -/
theorem finrank_betaConjSubfield {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Module.finrank ℚ (betaConjSubfield p e) = 4 := by
  have hr : (e : ℝ) - Real.sqrt p = (e : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt p := by push_cast; ring
  rw [betaConjSubfield_def, hr]
  exact finrank_beta_aux hp hef (s := -1) (Or.inr rfl)

/-- **Figure 1 TikZ erratum disproof** (`Hcf-2p.tex:190–215`): adjoining $\sqrt{\alpha}$ to
$\mathbb{Q}(\sqrt{p})$ produces the full degree-$8$ field $K = \mathbb{Q}(\sqrt{2}, \sqrt{p},
\sqrt{\alpha})$, not a quartic subfield (reflecting the swapped TikZ node identifiers `(E)` and
`(F)` in Figure 1). -/
theorem finrank_adjoin_sqrtPrime_sqrtAlpha_eq_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IntermediateField.adjoin ℚ {sqrtPrimeC p, sqrtAlphaC e f} = quarticClassField p e f ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ {sqrtPrimeC p, sqrtAlphaC e f}) = 8 := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  set L := IntermediateField.adjoin ℚ {sqrtPrimeC p, sqrtAlphaC e f}
  have hsq : (sqrtAlphaC e f) ^ 2 ∈ L := pow_mem (subset_adjoin ℚ _ (by simp)) 2
  have h2L : sqrtTwoC ∈ L := by
    rw [sqrtAlphaC_sq, alphaC_eq] at hsq
    have hmul : (f : ℂ) * sqrtTwoC ∈ L := by simpa using sub_mem hsq (L.intCast_mem e)
    have hdiv := div_mem hmul (L.intCast_mem f)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hf)] at hdiv
  have hEq : L = quarticClassField p e f := by
    apply le_antisymm
    · rw [adjoin_le_iff]; rintro x (rfl | rfl)
      · exact sqrtPrimeC_mem_quarticClassField p hf
      · rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [quarticClassField_def, adjoin_le_iff]; rintro x (rfl | rfl)
      · rw [sqrtTwoPrimeC_def]; exact mul_mem h2L (subset_adjoin ℚ _ (by simp))
      · exact subset_adjoin ℚ _ (by simp)
  exact ⟨hEq, hEq ▸ finrank_quarticClassField hp hp2 hef⟩

private lemma notMem_adjoin_of_aut {K : IntermediateField ℚ ℂ} {S : Set ℂ} {x : ℂ}
    (hS : ∀ s ∈ S, s ∈ K) (hxK : x ∈ K) (φ : K ≃ₐ[ℚ] K)
    (hfix : ∀ s (hs : s ∈ S), φ ⟨s, hS s hs⟩ = ⟨s, hS s hs⟩)
    (hne : φ ⟨x, hxK⟩ ≠ ⟨x, hxK⟩) :
    x ∉ IntermediateField.adjoin ℚ S := by
  intro hx
  set F : IntermediateField ℚ ℂ := (IntermediateField.fixedField (Subgroup.zpowers φ)).map K.val
  have hle : IntermediateField.adjoin ℚ S ≤ F := by
    rw [IntermediateField.adjoin_le_iff]; intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_map]
    refine ⟨⟨s, hS s hs⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hpow : ∀ k : ℕ, (φ ^ k) ⟨s, hS s hs⟩ = ⟨s, hS s hs⟩ := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix s hs]
    cases n with
    | ofNat k => exact hpow k
    | negSucc k =>
      rw [zpow_negSucc]; exact (AlgEquiv.symm_apply_eq (φ ^ (k + 1))).mpr (hpow (k + 1)).symm
  have hxF : x ∈ F := hle hx
  rw [IntermediateField.mem_map] at hxF
  obtain ⟨y, hy, hyx⟩ := hxF
  rw [IntermediateField.mem_fixedField_iff] at hy
  have hy_eq : y = ⟨x, hxK⟩ := Subtype.ext hyx
  exact hne (hy_eq ▸ hy φ (Subgroup.mem_zpowers φ))

/-- Pairwise distinctness of the five quartic intermediate fields in Figure 1
(`Hcf-2p.tex:186–215`): $k_{\mathrm{gen}}$, $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha})$,
$\mathbb{Q}(\sqrt{2}, \sqrt{\alpha'})$, $\mathbb{Q}(\sqrt{p}, \sqrt{\beta})$, and
$\mathbb{Q}(\sqrt{p}, \sqrt{\beta'})$ for any odd prime $p = e^2 - 2f^2$. -/
theorem figure1_quarticSubfields_pairwise_ne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    genusField2p p ≠ alphaSubfield e f ∧
      genusField2p p ≠ alphaConjSubfield e f ∧
      genusField2p p ≠ betaSubfield p e ∧
      genusField2p p ≠ betaConjSubfield p e ∧
      alphaSubfield e f ≠ alphaConjSubfield e f ∧
      alphaSubfield e f ≠ betaSubfield p e ∧
      alphaSubfield e f ≠ betaConjSubfield p e ∧
      alphaConjSubfield e f ≠ betaSubfield p e ∧
      alphaConjSubfield e f ≠ betaConjSubfield p e ∧
      betaSubfield p e ≠ betaConjSubfield p e := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  let K := quarticClassField p e f
  let z1K : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let z2K : K := ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  let sq2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let sqpK : K := ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p hf⟩
  obtain ⟨t, c, -, -, -, -, -, -, -, ⟨hc2, _, hc1, hc2p⟩, ⟨ht2, htp, htz1, htz2⟩,
    ⟨hσ2, hσp, hσ1, hσz2⟩⟩ := exists_quartic_d4_generators hp hp2 hef
  have hsq2_ne : sq2K ≠ -sq2K := fun h => by
    have hC : sqrtTwoC = -sqrtTwoC := congrArg Subtype.val h
    exact sqrtTwoC_ne_zero (by linear_combination hC / 2)
  have hz1_ne : z1K ≠ -z1K := fun h => by
    have hC : sqrtAlphaC e f = -sqrtAlphaC e f := congrArg Subtype.val h
    have h0 : sqrtAlphaC e f = 0 := by linear_combination hC / 2
    have hsq : alphaC e f = 0 := by rw [← sqrtAlphaC_sq, h0]; norm_num
    have hnorm := congrArg (fun w : ℂ => w * alphaConjC e f) hsq
    have hprod : alphaC e f * alphaConjC e f = (p : ℂ) := by
      rw [alphaC_eq, alphaConjC_eq]
      have hefC : (p : ℂ) = (e : ℂ) ^ 2 - 2 * (f : ℂ) ^ 2 := by exact_mod_cast hef
      linear_combination -hefC - (f : ℂ) ^ 2 * sqrtTwoC_sq
    rw [hprod, zero_mul] at hnorm
    exact Nat.cast_ne_zero.mpr hp.ne_zero hnorm
  have hz2_ne : z2K ≠ -z2K := fun h => by
    have hC : sqrtAlphaConjC e f = -sqrtAlphaConjC e f := congrArg Subtype.val h
    have h0 : sqrtAlphaConjC e f = 0 := by linear_combination hC / 2
    have hsq : alphaConjC e f = 0 := by rw [← sqrtAlphaConjC_sq, h0]; norm_num
    have hnorm := congrArg (fun w : ℂ => alphaC e f * w) hsq
    have hprod : alphaC e f * alphaConjC e f = (p : ℂ) := by
      rw [alphaC_eq, alphaConjC_eq]
      have hefC : (p : ℂ) = (e : ℂ) ^ 2 - 2 * (f : ℂ) ^ 2 := by exact_mod_cast hef
      linear_combination -hefC - (f : ℂ) ^ 2 * sqrtTwoC_sq
    rw [hprod, mul_zero] at hnorm
    exact Nat.cast_ne_zero.mpr hp.ne_zero hnorm
  let σ := t * c
  have hσ2_sq2 : (σ ^ 2) sq2K = sq2K := by
    rw [sq, AlgEquiv.mul_apply, hσ2, map_neg, hσ2, neg_neg]
  have hσ2_sqp : (σ ^ 2) sqpK = sqpK := by
    rw [sq, AlgEquiv.mul_apply, hσp, map_neg, hσp, neg_neg]
  have hσ2_z1 : (σ ^ 2) z1K = -z1K := by rw [sq, AlgEquiv.mul_apply, hσ1, hσz2]
  have hσ2_z2 : (σ ^ 2) z2K = -z2K := by rw [sq, AlgEquiv.mul_apply, hσz2, map_neg, hσ1]
  have hnot_G_A : genusField2p p ≠ alphaSubfield e f := fun h => by
    have hmem : sqrtAlphaC e f ∈ genusField2p p :=
      h ▸ (by rw [alphaSubfield_def]; exact subset_adjoin ℚ _ (by simp))
    rw [genusField2p_def] at hmem
    exact notMem_adjoin_of_aut (K := K) (S := {sqrtTwoC, sqrtPrimeC p})
      (fun s hs => by rcases hs with rfl | rfl <;> [exact sq2K.2; exact sqpK.2])
      z1K.2 (σ ^ 2) (fun s hs => by rcases hs with rfl | rfl <;> [exact hσ2_sq2; exact hσ2_sqp])
      (by change (σ ^ 2) z1K ≠ z1K; rw [hσ2_z1]; exact hz1_ne.symm) hmem
  have hnot_G_Ap : genusField2p p ≠ alphaConjSubfield e f := fun h => by
    have hmem : sqrtAlphaConjC e f ∈ genusField2p p :=
      h ▸ (by rw [alphaConjSubfield_def]; exact subset_adjoin ℚ _ (by simp))
    rw [genusField2p_def] at hmem
    exact notMem_adjoin_of_aut (K := K) (S := {sqrtTwoC, sqrtPrimeC p})
      (fun s hs => by rcases hs with rfl | rfl <;> [exact sq2K.2; exact sqpK.2])
      z2K.2 (σ ^ 2) (fun s hs => by rcases hs with rfl | rfl <;> [exact hσ2_sq2; exact hσ2_sqp])
      (by change (σ ^ 2) z2K ≠ z2K; rw [hσ2_z2]; exact hz2_ne.symm) hmem
  have hnot_A_Ap : alphaSubfield e f ≠ alphaConjSubfield e f := fun h => by
    have hmem : sqrtAlphaConjC e f ∈ alphaSubfield e f :=
      h ▸ (by rw [alphaConjSubfield_def]; exact subset_adjoin ℚ _ (by simp))
    rw [alphaSubfield_def] at hmem
    exact notMem_adjoin_of_aut (K := K) (S := {sqrtTwoC, sqrtAlphaC e f})
      (fun s hs => by rcases hs with rfl | rfl <;> [exact sq2K.2; exact z1K.2])
      z2K.2 c (fun s hs => by rcases hs with rfl | rfl <;> [exact hc2; exact hc1])
      (by change c z2K ≠ z2K; rw [hc2p]; exact hz2_ne.symm) hmem
  set b1 : ℂ := cSqrtReal (2 * ((e : ℝ) + Real.sqrt p))
  set b2 : ℂ := cSqrtReal (2 * ((e : ℝ) - Real.sqrt p))
  have hb_ne : ∀ {s : ℤ}, (s = 1 ∨ s = -1) →
      cSqrtReal (2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p)) ≠ 0 := by
    intro s hs h0
    have hsq0 : (cSqrtReal (2 * ((e : ℝ) + (s : ℝ) * Real.sqrt p))) ^ 2 = 0 := by rw [h0]; norm_num
    rw [cSqrtReal_sq] at hsq0
    have hR : (e : ℝ) + (s : ℝ) * Real.sqrt p = 0 := by
      have hC := Complex.ofReal_eq_zero.mp hsq0; linarith
    have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hpR : (p : ℝ) = (e : ℝ) ^ 2 := by
      have h1 : (s : ℝ) * Real.sqrt p = -(e : ℝ) := by linarith
      calc (p : ℝ) = ((s : ℝ) * Real.sqrt p) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), hs2, one_mul]
        _ = (e : ℝ) ^ 2 := by rw [h1]; ring
    have hpQ : ((p : ℤ) : ℚ) = (e : ℚ) ^ 2 := by exact_mod_cast hpR
    exact not_isSquare_prime_rat_loc hp ⟨e, by linear_combination hpQ⟩
  have hb1_ne : b1 ≠ 0 := by
    have hr : 2 * ((e : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt p) = 2 * ((e : ℝ) + Real.sqrt p) := by
      push_cast; ring
    change cSqrtReal (2 * ((e : ℝ) + Real.sqrt p)) ≠ 0
    rw [← hr]; exact hb_ne (s := 1) (Or.inl rfl)
  have hb2_ne : b2 ≠ 0 := by
    have hr : 2 * ((e : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt p) = 2 * ((e : ℝ) - Real.sqrt p) := by
      push_cast; ring
    change cSqrtReal (2 * ((e : ℝ) - Real.sqrt p)) ≠ 0
    rw [← hr]; exact hb_ne (s := -1) (Or.inr rfl)
  let b1K : K := ⟨b1, betaSubfield_le_quarticClassField hef hf
    (by rw [betaSubfield_def]; exact subset_adjoin ℚ _ (Or.inr rfl))⟩
  let b2K : K := ⟨b2, betaConjSubfield_le_quarticClassField hef hf
    (by rw [betaConjSubfield_def]; exact subset_adjoin ℚ _ (Or.inr rfl))⟩
  have hb1_sq_C : b1 ^ 2 = 2 * ((e : ℂ) + sqrtPrimeC p) := by
    rw [cSqrtReal_sq, sqrtPrimeC_def]; push_cast; ring
  have hb2_sq_C : b2 ^ 2 = 2 * ((e : ℂ) - sqrtPrimeC p) := by
    rw [cSqrtReal_sq, sqrtPrimeC_def]; push_cast; ring
  let t2 := σ ^ 2 * t
  have ht2_sq2 : t2 sq2K = -sq2K := by rw [AlgEquiv.mul_apply, ht2, map_neg, hσ2_sq2]
  have ht2_sqp : t2 sqpK = sqpK := by rw [AlgEquiv.mul_apply, htp, hσ2_sqp]
  have ht2_z1 : t2 z1K = -z2K := by rw [AlgEquiv.mul_apply, htz1, hσ2_z2]
  have ht2_z2 : t2 z2K = -z1K := by rw [AlgEquiv.mul_apply, htz2, hσ2_z1]
  have hpm_acts : (t (z1K + z2K) = z1K + z2K ∧ t (z1K - z2K) = -(z1K - z2K)) ∧
      (t2 (z1K + z2K) = -(z1K + z2K) ∧ t2 (z1K - z2K) = z1K - z2K) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [map_add, htz1, htz2, add_comm]
    · rw [map_sub, htz1, htz2]; ring
    · rw [map_add, ht2_z1, ht2_z2]; ring
    · rw [map_sub, ht2_z1, ht2_z2]; ring
  have hB_facts : sqrtTwoC ∉ betaSubfield p e ∧ sqrtTwoC ∉ betaConjSubfield p e ∧
      betaSubfield p e ≠ betaConjSubfield p e := by
    obtain ⟨hadd, hsub⟩ := sq_sqrtAlpha_add_sub hef
    by_cases he : 0 ≤ e
    · rw [ite_eq_left he] at hadd hsub
      have hb1_or : b1K = z1K + z2K ∨ b1K = -(z1K + z2K) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hb1_sq_C.trans hadd.symm) with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have hb2_or : b2K = z1K - z2K ∨ b2K = -(z1K - z2K) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hb2_sq_C.trans hsub.symm) with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have htb1 : t b1K = b1K := by
        rcases hb1_or with h | h <;> rw [h]
        · exact hpm_acts.1.1
        · rw [map_neg, hpm_acts.1.1]
      have htb2 : t b2K = -b2K := by
        rcases hb2_or with h | h <;> rw [h]
        · exact hpm_acts.1.2
        · rw [map_neg, hpm_acts.1.2]
      have ht2b2 : t2 b2K = b2K := by
        rcases hb2_or with h | h <;> rw [h]
        · exact hpm_acts.2.2
        · rw [map_neg, hpm_acts.2.2]
      have hs2_B : sqrtTwoC ∉ betaSubfield p e := by
        rw [betaSubfield_def]
        exact notMem_adjoin_of_aut (K := K) (S := {sqrtPrimeC p, b1})
          (fun s hs => by rcases hs with rfl | rfl <;> [exact sqpK.2; exact b1K.2])
          sq2K.2 t (fun s hs => by rcases hs with rfl | rfl <;> [exact htp; exact htb1])
          (by change t sq2K ≠ sq2K; rw [ht2]; exact hsq2_ne.symm)
      have hs2_Bp : sqrtTwoC ∉ betaConjSubfield p e := by
        rw [betaConjSubfield_def]
        exact notMem_adjoin_of_aut (K := K) (S := {sqrtPrimeC p, b2})
          (fun s hs => by rcases hs with rfl | rfl <;> [exact sqpK.2; exact b2K.2])
          sq2K.2 t2 (fun s hs => by rcases hs with rfl | rfl <;> [exact ht2_sqp; exact ht2b2])
          (by change t2 sq2K ≠ sq2K; rw [ht2_sq2]; exact hsq2_ne.symm)
      have hB_Bp : betaSubfield p e ≠ betaConjSubfield p e := fun heq => by
        have hb2_mem : b2 ∈ betaConjSubfield p e := by
          rw [betaConjSubfield_def]; exact subset_adjoin ℚ _ (Or.inr rfl)
        rw [← heq, betaSubfield_def] at hb2_mem
        have hb2K_ne : b2K ≠ -b2K := fun h => hb2_ne (by
          have hC : b2 = -b2 := congrArg Subtype.val h; linear_combination hC / 2)
        exact notMem_adjoin_of_aut (K := K) (S := {sqrtPrimeC p, b1})
          (fun s hs => by rcases hs with rfl | rfl <;> [exact sqpK.2; exact b1K.2])
          b2K.2 t (fun s hs => by rcases hs with rfl | rfl <;> [exact htp; exact htb1])
          (by change t b2K ≠ b2K; rw [htb2]; exact hb2K_ne.symm) hb2_mem
      exact ⟨hs2_B, hs2_Bp, hB_Bp⟩
    · rw [ite_eq_right he] at hadd hsub
      have hb1_or : b1K = z1K - z2K ∨ b1K = -(z1K - z2K) := by
        have hsq : b1 ^ 2 = (sqrtAlphaC e f - sqrtAlphaConjC e f) ^ 2 := by
          rw [hb1_sq_C, hsub]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have hb2_or : b2K = z1K + z2K ∨ b2K = -(z1K + z2K) := by
        have hsq : b2 ^ 2 = (sqrtAlphaC e f + sqrtAlphaConjC e f) ^ 2 := by
          rw [hb2_sq_C, hadd]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have ht2b1 : t2 b1K = b1K := by
        rcases hb1_or with h | h <;> rw [h]
        · exact hpm_acts.2.2
        · rw [map_neg, hpm_acts.2.2]
      have htb1 : t b1K = -b1K := by
        rcases hb1_or with h | h <;> rw [h]
        · exact hpm_acts.1.2
        · rw [map_neg, hpm_acts.1.2]
      have htb2 : t b2K = b2K := by
        rcases hb2_or with h | h <;> rw [h]
        · exact hpm_acts.1.1
        · rw [map_neg, hpm_acts.1.1]
      have hs2_B : sqrtTwoC ∉ betaSubfield p e := by
        rw [betaSubfield_def]
        exact notMem_adjoin_of_aut (K := K) (S := {sqrtPrimeC p, b1})
          (fun s hs => by rcases hs with rfl | rfl <;> [exact sqpK.2; exact b1K.2])
          sq2K.2 t2 (fun s hs => by rcases hs with rfl | rfl <;> [exact ht2_sqp; exact ht2b1])
          (by change t2 sq2K ≠ sq2K; rw [ht2_sq2]; exact hsq2_ne.symm)
      have hs2_Bp : sqrtTwoC ∉ betaConjSubfield p e := by
        rw [betaConjSubfield_def]
        exact notMem_adjoin_of_aut (K := K) (S := {sqrtPrimeC p, b2})
          (fun s hs => by rcases hs with rfl | rfl <;> [exact sqpK.2; exact b2K.2])
          sq2K.2 t (fun s hs => by rcases hs with rfl | rfl <;> [exact htp; exact htb2])
          (by change t sq2K ≠ sq2K; rw [ht2]; exact hsq2_ne.symm)
      have hB_Bp : betaSubfield p e ≠ betaConjSubfield p e := fun heq => by
        have hb1_mem : b1 ∈ betaSubfield p e := by
          rw [betaSubfield_def]; exact subset_adjoin ℚ _ (Or.inr rfl)
        rw [heq, betaConjSubfield_def] at hb1_mem
        have hb1K_ne : b1K ≠ -b1K := fun h => hb1_ne (by
          have hC : b1 = -b1 := congrArg Subtype.val h; linear_combination hC / 2)
        exact notMem_adjoin_of_aut (K := K) (S := {sqrtPrimeC p, b2})
          (fun s hs => by rcases hs with rfl | rfl <;> [exact sqpK.2; exact b2K.2])
          b1K.2 t (fun s hs => by rcases hs with rfl | rfl <;> [exact htp; exact htb2])
          (by change t b1K ≠ b1K; rw [htb1]; exact hb1K_ne.symm) hb1_mem
      exact ⟨hs2_B, hs2_Bp, hB_Bp⟩
  have h2G : sqrtTwoC ∈ genusField2p p := by
    rw [genusField2p_def]; exact subset_adjoin ℚ _ (by simp)
  have h2A : sqrtTwoC ∈ alphaSubfield e f := by
    rw [alphaSubfield_def]; exact subset_adjoin ℚ _ (by simp)
  have h2Ap : sqrtTwoC ∈ alphaConjSubfield e f := by
    rw [alphaConjSubfield_def]; exact subset_adjoin ℚ _ (by simp)
  exact ⟨hnot_G_A, hnot_G_Ap, fun h => hB_facts.1 (h ▸ h2G), fun h => hB_facts.2.1 (h ▸ h2G),
    hnot_A_Ap, fun h => hB_facts.1 (h ▸ h2A), fun h => hB_facts.2.1 (h ▸ h2A),
    fun h => hB_facts.1 (h ▸ h2Ap), fun h => hB_facts.2.1 (h ▸ h2Ap), hB_facts.2.2⟩

end Papers.arxiv_2510_10295

end
