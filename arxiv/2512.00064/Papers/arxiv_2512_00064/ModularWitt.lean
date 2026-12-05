module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Witt type
   Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures", arXiv:2512.00064 (v1),
   https://arxiv.org/abs/2512.00064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00064.LawdenAppendix
public import Papers.arxiv_2512_00064.WittGlaisher

/-!
# Section 4.3: Modular `S` and `T` Transformations of Witt Realizations (`arXiv:2512.00064v1`)

Formalizes Section 4.3 (`\label{mod}`, `CK_ijtp.tex:517-585`) of Chakraborty (`arXiv:2512.00064v1`):
- **Section 4.3.1 (`CK_ijtp.tex:520-548`)**: Lawden theta relation `lawdenTheta_S_relations`, all
  12 Jacobi germ `S`-pullbacks `table5_S_germ_identities` (`\label{ta4}`, Table 5), and pushforward
  realizations `scaleWittEquiv_wittNcScDc_elliptic_S`, `scaleWittEquiv_wittNcScDc_other_S`, and
  `scaleWittEquiv_wittNsCsDs_wittNdCdSd_elliptic_S` along `ζ = I * z` (`τ' = -1/τ`).
- **Section 4.3.2 (`CK_ijtp.tex:551-585`)**: theta `T`-relations `lawdenTheta_T_relations`,
  transformed moduli `jacobiModulus_T_lawden`, norm formula `norm_jacobiModulus_T_ofImag` and
  surjectivity onto `(0, ∞)` (`exists_ofImag_norm_jacobiModulus_T_eq`), `T`-pullback identities
  `tableT_germ_identities`, and pushforward realizations `scaleWittEquiv_wittNdCdSd_elliptic_T`,
  `scaleWittEquiv_wittNdCdSd_doublyHyperbolic_T`, and `scaleWittEquiv_wittNdCdSd_hyp_coHyp_T` along
  `u = k' * z` (`τ' = 1 + τ`).
-/

namespace Papers.arxiv_2512_00064

public section

open Complex Filter
open TauCeti (meromorphicGerms)
open scoped MatrixGroups Real Topology UpperHalfPlane

/-! ### Section 4.3: Modular `S` and `T` Transformations of Witt Realizations -/

section ModularTransformations

private lemma scaleWittEquiv_eq_of_apply {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) {t : CKType}
    (φ : NormalizedCKLie ℂ t →ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀))
    (ψ : NormalizedCKLie ℂ t →ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ (c * z₀)) (meromorphicGerms ℂ (c * z₀)))
    {f₀ f₁ f₂ : meromorphicGerms ℂ z₀} {g₀ g₁ g₂ : meromorphicGerms ℂ (c * z₀)}
    (hφ : ∀ x, φ x = x.coordJ • meroWittField z₀ f₀ +
        x.coordP₁ • meroWittField z₀ f₁ + x.coordP₂ • meroWittField z₀ f₂)
    (hψ : ∀ x, ψ x = x.coordJ • meroWittField (c * z₀) g₀ +
        x.coordP₁ • meroWittField (c * z₀) g₁ + x.coordP₂ • meroWittField (c * z₀) g₂)
    (h0 : c • (scaleAlgEquiv c hc z₀).symm f₀ = g₀)
    (h1 : c • (scaleAlgEquiv c hc z₀).symm f₁ = g₁)
    (h2 : c • (scaleAlgEquiv c hc z₀).symm f₂ = g₂) :
    (scaleWittEquiv c hc z₀).toLieHom.comp φ = ψ := by
  ext x a
  rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, hφ, hψ, map_add, map_add, map_smul, map_smul,
    map_smul, scaleWittEquiv_meroWittField, scaleWittEquiv_meroWittField,
    scaleWittEquiv_meroWittField, h0, h1, h2]

private lemma scaleWittEquiv_apply_of_coords {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) {t : CKType}
    (φ : NormalizedCKLie ℂ t →ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀))
    {f₀ f₁ f₂ : meromorphicGerms ℂ z₀} {g₀ g₁ g₂ : meromorphicGerms ℂ (c * z₀)}
    (hφ : ∀ x, φ x = x.coordJ • meroWittField z₀ f₀ +
        x.coordP₁ • meroWittField z₀ f₁ + x.coordP₂ • meroWittField z₀ f₂)
    (h0 : c • (scaleAlgEquiv c hc z₀).symm f₀ = g₀)
    (h1 : c • (scaleAlgEquiv c hc z₀).symm f₁ = g₁)
    (h2 : c • (scaleAlgEquiv c hc z₀).symm f₂ = g₂)
    (x : NormalizedCKLie ℂ t) :
    scaleWittEquiv c hc z₀ (φ x) =
      x.coordJ • meroWittField (c * z₀) g₀ + x.coordP₁ • meroWittField (c * z₀) g₁ +
        x.coordP₂ • meroWittField (c * z₀) g₂ := by
  rw [hφ, map_add, map_add, map_smul, map_smul, map_smul, scaleWittEquiv_meroWittField,
    scaleWittEquiv_meroWittField, scaleWittEquiv_meroWittField, h0, h1, h2]

private lemma hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! #### Section 4.3.1: `S`-Transformation (`τ' = -1/τ`, Table 5, `CK_ijtp.tex:520-548`) -/

/-- `Θ₃(0 | -1/τ)² = -i τ Θ₃(0 | τ)²` and `sn(u | -1/τ)` derivation via Lawden theta functions
(`CK_ijtp.tex:521-533`). -/
theorem lawdenTheta_S_relations (τ : ℍ) (u : ℂ)
    (hreg : τ.IsRegularJacobiPoint (I * u)) (hc : τ.jacobiCn (I * u) ≠ 0) :
    let τ' := ModularGroup.S • τ
    let z' := u / (Real.pi * lawdenTheta₃ τ' 0 ^ 2)
    let z := u / (Real.pi * lawdenTheta₃ τ 0 ^ 2)
    lawdenTheta₃ τ' 0 ^ 2 = -I * (τ : ℂ) * lawdenTheta₃ τ 0 ^ 2 ∧
      (τ : ℂ) * z' = I * z ∧
      τ'.jacobiSn u = -I * τ.jacobiSc (I * u) := by
  intro τ' z' z
  have hc0 : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (τ : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow (-I * (τ : ℂ)) two_ne_zero
  have h3sq : lawdenTheta₃ τ' 0 ^ 2 = -I * (τ : ℂ) * lawdenTheta₃ τ 0 ^ 2 := by
    rw [lawdenTheta₃_eq_theta00, lawdenTheta₃_eq_theta00, zero_div,
      show (0 : ℂ) = 0 / (τ : ℂ) from (zero_div _).symm, PaperLib.UpperHalfPlane.theta00_S]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Complex.exp_zero, mul_one, mul_pow, hc0]
  refine ⟨h3sq, ?_, UpperHalfPlane.jacobiSn_S τ hreg hc⟩
  have h00 := PaperLib.UpperHalfPlane.theta00_zero_ne_zero τ
  dsimp only [z', z]
  rw [lawdenTheta₃_eq_theta00, zero_div] at h3sq ⊢
  rw [h3sq]
  field_simp [hpi_ne, τ.ne_zero, h00, I_ne_zero]; rw [I_sq]; ring

private lemma eventually_S_regular (τ : ℍ) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, τ.IsRegularJacobiPoint (I * z) ∧
      τ.jacobiCn (I * z) ≠ 0 ∧ τ.jacobiSn (I * z) ≠ 0 ∧ τ.jacobiDn (I * z) ≠ 0 := by
  have ht : Tendsto (fun z : ℂ ↦ I * z) (𝓝[≠] z₀) (𝓝[≠] (I * z₀)) :=
    (Homeomorph.mulLeft₀ I I_ne_zero).toOpenPartialHomeomorph.tendsto_nhdsNE (Set.mem_univ z₀)
  exact ht.eventually ((τ.eventually_isRegularJacobiPoint (I * z₀)).and
    ((τ.eventually_jacobiCn_ne_zero (I * z₀)).and
      ((τ.eventually_jacobiSn_ne_zero (I * z₀)).and (τ.eventually_jacobiDn_ne_zero (I * z₀)))))

/-- Table 5 (`\label{ta4}`, `CK_ijtp.tex:536-547`) on `meromorphicGerms`: all twelve `S`-pullback
identities under `ζ = I * z`. -/
theorem table5_S_germ_identities (τ : ℍ) (z₀ : ℂ) :
    let e := scaleAlgEquiv I I_ne_zero z₀
    (e ((-I) • snGerm τ (I * z₀)) = scGerm (ModularGroup.S • τ) z₀) ∧
    (e (cnGerm τ (I * z₀)) = ncGerm (ModularGroup.S • τ) z₀) ∧
    (e (dnGerm τ (I * z₀)) = dcGerm (ModularGroup.S • τ) z₀) ∧
    (e (I • nsGerm τ (I * z₀)) = csGerm (ModularGroup.S • τ) z₀) ∧
    (e (I • dsGerm τ (I * z₀)) = dsGerm (ModularGroup.S • τ) z₀) ∧
    (e (I • csGerm τ (I * z₀)) = nsGerm (ModularGroup.S • τ) z₀) ∧
    (e (cdGerm τ (I * z₀)) = ndGerm (ModularGroup.S • τ) z₀) ∧
    (e (ndGerm τ (I * z₀)) = cdGerm (ModularGroup.S • τ) z₀) ∧
    (e ((-I) • sdGerm τ (I * z₀)) = sdGerm (ModularGroup.S • τ) z₀) ∧
    (e (ncGerm τ (I * z₀)) = cnGerm (ModularGroup.S • τ) z₀) ∧
    (e ((-I) • scGerm τ (I * z₀)) = snGerm (ModularGroup.S • τ) z₀) ∧
    (e (dcGerm τ (I * z₀)) = dnGerm (ModularGroup.S • τ) z₀) := by
  intro e
  have hev := eventually_S_regular τ z₀
  have step : ∀ {c : ℂ} {fτ fS : ℂ → ℂ} {hfτ : MeromorphicAt fτ (I * z₀)}
      {hfS : MeromorphicAt fS z₀} {gτ : meromorphicGerms ℂ (I * z₀)}
      {gS : meromorphicGerms ℂ z₀}, gτ = meromorphicGerms.mk fτ hfτ →
      gS = meromorphicGerms.mk fS hfS →
      (∀ z, τ.IsRegularJacobiPoint (I * z) → τ.jacobiCn (I * z) ≠ 0 →
        τ.jacobiSn (I * z) ≠ 0 → τ.jacobiDn (I * z) ≠ 0 → fS z = c * fτ (I * z)) →
      e (c • gτ) = gS := by
    intro c fτ fS hfτ hfS gτ gS hτ hS hid
    rw [hτ, hS, ← meromorphicGerms.mk_smul]
    exact scaleAlgEquiv_mk I I_ne_zero z₀ (hfτ.const_smul c) hfS
      (hev.mono fun z ⟨hr, hc, hs, hd⟩ ↦ by simpa [smul_eq_mul] using (hid z hr hc hs hd).symm)
  have step1 : ∀ {fτ fS : ℂ → ℂ} {hfτ : MeromorphicAt fτ (I * z₀)}
      {hfS : MeromorphicAt fS z₀} {gτ : meromorphicGerms ℂ (I * z₀)}
      {gS : meromorphicGerms ℂ z₀}, gτ = meromorphicGerms.mk fτ hfτ →
      gS = meromorphicGerms.mk fS hfS →
      (∀ z, τ.IsRegularJacobiPoint (I * z) → τ.jacobiCn (I * z) ≠ 0 →
        τ.jacobiSn (I * z) ≠ 0 → τ.jacobiDn (I * z) ≠ 0 → fS z = fτ (I * z)) →
      e gτ = gS := fun hτ hS hid ↦ by
    simpa only [one_smul] using step (c := 1) hτ hS fun z hr hc hs hd ↦ by
      rw [one_mul]; exact hid z hr hc hs hd
  exact ⟨step (snGerm_def _ _) (scGerm_mk _ _) fun z hr hc _ _ ↦ τ.jacobiSc_S hr hc,
    step1 (cnGerm_def _ _) (ncGerm_mk _ _) fun z hr hc _ _ ↦ τ.jacobiNc_S hr hc,
    step1 (dnGerm_def _ _) (dcGerm_mk _ _) fun z hr hc _ _ ↦ τ.jacobiDc_S hr hc,
    step (nsGerm_mk _ _) (csGerm_mk _ _) fun z hr hc hs _ ↦ τ.jacobiCs_S hr hc hs,
    step (dsGerm_mk _ _) (dsGerm_mk _ _) fun z hr hc hs _ ↦ τ.jacobiDs_S hr hc hs,
    step (csGerm_mk _ _) (nsGerm_mk _ _) fun z hr hc hs _ ↦ τ.jacobiNs_S hr hc hs,
    step1 (cdGerm_mk _ _) (ndGerm_mk _ _) fun z hr hc _ hd ↦ τ.jacobiNd_S hr hc hd,
    step1 (ndGerm_mk _ _) (cdGerm_mk _ _) fun z hr hc _ hd ↦ τ.jacobiCd_S hr hc hd,
    step (sdGerm_mk _ _) (sdGerm_mk _ _) fun z hr hc _ hd ↦ τ.jacobiSd_S hr hc hd,
    step1 (ncGerm_mk _ _) (cnGerm_def _ _) fun z hr hc _ _ ↦ τ.jacobiCn_S hr hc,
    step (scGerm_mk _ _) (snGerm_def _ _) fun z hr hc _ _ ↦ τ.jacobiSn_S hr hc,
    step1 (dcGerm_mk _ _) (dnGerm_def _ _) fun z hr hc _ _ ↦ τ.jacobiDn_S hr hc⟩

private lemma scaleAlgEquiv_S_inv (c : ℂ) {z₀ : ℂ}
    {gτ : meromorphicGerms ℂ (I * z₀)} {gS : meromorphicGerms ℂ z₀}
    (h : scaleAlgEquiv I I_ne_zero z₀ (c • gτ) = gS) :
    (scaleAlgEquiv I I_ne_zero z₀).symm gS = c • gτ :=
  (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr h.symm

/-- Elliptic `S`-pushforward (`CK_ijtp.tex:548`): pushing forward Table 2 Row 1 at modulus
`k' = (S • τ).jacobiModulus` along `ζ = I * z` yields the `{sn, cn, dn}` elliptic realization
`{-k'⁻¹ dn(ζ; k) ∂_ζ, i k'⁻¹ cn(ζ; k) ∂_ζ, i sn(ζ; k) ∂_ζ}`. -/
theorem scaleWittEquiv_wittNcScDc_elliptic_S (τ : ℍ) (z₀ : ℂ) :
    (scaleWittEquiv I I_ne_zero z₀).toLieHom.comp (wittNcScDc .elliptic (ModularGroup.S • τ) z₀) =
      wittSnCnDnElliptic τ (I * z₀) := by
  have ht := table5_S_germ_identities τ z₀
  dsimp only at ht
  have hsc := scaleAlgEquiv_S_inv (-I) ht.1
  have hnc : (scaleAlgEquiv I I_ne_zero z₀).symm (ncGerm (ModularGroup.S • τ) z₀) =
      cnGerm τ (I * z₀) := (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr ht.2.1.symm
  have hdc : (scaleAlgEquiv I I_ne_zero z₀).symm (dcGerm (ModularGroup.S • τ) z₀) =
      dnGerm τ (I * z₀) := (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr ht.2.2.1.symm
  refine scaleWittEquiv_eq_of_apply I_ne_zero z₀ _ _
    (wittNcScDc_elliptic_apply (ModularGroup.S • τ) z₀) (wittSnCnDnElliptic_apply τ (I * z₀))
    ?_ ?_ ?_
  · rw [map_smul, hdc, UpperHalfPlane.jacobiModulus_S, smul_smul]; congr 1
    rw [mul_div_assoc', Complex.I_mul_I]; ring
  · rw [map_smul, hnc, UpperHalfPlane.jacobiModulus_S, smul_smul, div_eq_mul_inv]
  · rw [map_smul, hsc, smul_smul, smul_smul]; congr 1
    rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]

/-- Hyperbolic, co-hyperbolic, and doubly-hyperbolic `S`-pushforwards of `wittNcScDc` under
`ζ = I * z` (`CK_ijtp.tex:536-548`). -/
theorem scaleWittEquiv_wittNcScDc_other_S (τ : ℍ) (z₀ : ℂ) :
    let ω := τ.jacobiCompModulus
    let Φ := scaleWittEquiv I I_ne_zero z₀
    (∀ x : NormalizedCKLie ℂ .hyperbolic,
      Φ (wittNcScDc .hyperbolic (ModularGroup.S • τ) z₀ x) =
        x.coordJ • meroWittField (I * z₀) ((-ω⁻¹) • dnGerm τ (I * z₀)) +
        x.coordP₁ • meroWittField (I * z₀) ((-1 : ℂ) • snGerm τ (I * z₀)) +
        x.coordP₂ • meroWittField (I * z₀) (ω⁻¹ • cnGerm τ (I * z₀))) ∧
    (∀ x : NormalizedCKLie ℂ .coHyperbolic,
      Φ (wittNcScDc .coHyperbolic (ModularGroup.S • τ) z₀ x) =
        x.coordJ • meroWittField (I * z₀) ((I / ω) • dnGerm τ (I * z₀)) +
        x.coordP₁ • meroWittField (I * z₀) ((I / ω) • cnGerm τ (I * z₀)) +
        x.coordP₂ • meroWittField (I * z₀) (snGerm τ (I * z₀))) ∧
    (∀ x : NormalizedCKLie ℂ .doublyHyperbolic,
      Φ (wittNcScDc .doublyHyperbolic (ModularGroup.S • τ) z₀ x) =
        x.coordJ • meroWittField (I * z₀) ((I / ω) • dnGerm τ (I * z₀)) +
        x.coordP₁ • meroWittField (I * z₀) ((-ω⁻¹) • cnGerm τ (I * z₀)) +
        x.coordP₂ • meroWittField (I * z₀) (I • snGerm τ (I * z₀))) := by
  intro ω Φ
  have ht := table5_S_germ_identities τ z₀
  dsimp only at ht
  have hsc := scaleAlgEquiv_S_inv (-I) ht.1
  have hnc : (scaleAlgEquiv I I_ne_zero z₀).symm (ncGerm (ModularGroup.S • τ) z₀) =
      cnGerm τ (I * z₀) := (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr ht.2.1.symm
  have hdc : (scaleAlgEquiv I I_ne_zero z₀).symm (dcGerm (ModularGroup.S • τ) z₀) =
      dnGerm τ (I * z₀) := (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr ht.2.2.1.symm
  have hIdn : I • (scaleAlgEquiv I I_ne_zero z₀).symm (dcGerm (ModularGroup.S • τ) z₀) =
      I • dnGerm τ (I * z₀) := by rw [hdc]
  have hIcn : I • (scaleAlgEquiv I I_ne_zero z₀).symm (ncGerm (ModularGroup.S • τ) z₀) =
      I • cnGerm τ (I * z₀) := by rw [hnc]
  have hIsn : I • (scaleAlgEquiv I I_ne_zero z₀).symm (scGerm (ModularGroup.S • τ) z₀) =
      snGerm τ (I * z₀) := by
    rw [hsc, smul_smul, show I * -I = -(I * I) by ring, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨fun x ↦ scaleWittEquiv_apply_of_coords I_ne_zero z₀ _
      (wittNcScDc_hyperbolic_apply (ModularGroup.S • τ) z₀) ?_ ?_ ?_ x,
    fun x ↦ scaleWittEquiv_apply_of_coords I_ne_zero z₀ _
      (wittNcScDc_coHyperbolic_apply (ModularGroup.S • τ) z₀) ?_ ?_ ?_ x,
    fun x ↦ scaleWittEquiv_apply_of_coords I_ne_zero z₀ _
      (wittNcScDc_doublyHyperbolic_apply (ModularGroup.S • τ) z₀) ?_ ?_ ?_ x⟩
  · rw [map_smul, smul_comm, hIdn, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1
    rw [div_eq_mul_inv, mul_comm _ I, ← mul_assoc, Complex.I_mul_I]; ring
  · rw [map_smul, smul_comm, hIsn, neg_one_smul]
  · rw [map_smul, smul_comm, hIcn, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1
    dsimp only [ω]; rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I]; ring
  · rw [map_smul, smul_comm, hIdn, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1; ring
  · rw [map_smul, smul_comm, hIcn, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1; ring
  · rw [one_smul, hIsn]
  · rw [map_smul, smul_comm, hIdn, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1; ring
  · rw [map_smul, smul_comm, hIcn, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1
    dsimp only [ω]; rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring
  · rw [map_smul, smul_comm, hIsn]

/-- Elliptic `S`-pushforwards of Tables 3 and 4 under `ζ = I * z`: `wittNsCsDs` maps to
`{-i/k' cs, -i/k ns, -(k k')⁻¹ ds}` and `wittNdCdSd` maps to `{-i cd, -nd, i sd}`
(`CK_ijtp.tex:536-548`). -/
theorem scaleWittEquiv_wittNsCsDs_wittNdCdSd_elliptic_S (τ : ℍ) (z₀ : ℂ) :
    let k := τ.jacobiModulus; let ω := τ.jacobiCompModulus
    let Φ := scaleWittEquiv I I_ne_zero z₀
    (∀ x : NormalizedCKLie ℂ .elliptic,
      Φ (wittNsCsDs .elliptic (ModularGroup.S • τ) z₀ x) =
        x.coordJ • meroWittField (I * z₀) ((-I / ω) • csGerm τ (I * z₀)) +
        x.coordP₁ • meroWittField (I * z₀) ((-I / k) • nsGerm τ (I * z₀)) +
        x.coordP₂ • meroWittField (I * z₀) ((-(ω * k)⁻¹) • dsGerm τ (I * z₀))) ∧
    (∀ x : NormalizedCKLie ℂ .elliptic,
      Φ (wittNdCdSd .elliptic (ModularGroup.S • τ) z₀ x) =
        x.coordJ • meroWittField (I * z₀) ((-I) • cdGerm τ (I * z₀)) +
        x.coordP₁ • meroWittField (I * z₀) (-ndGerm τ (I * z₀)) +
        x.coordP₂ • meroWittField (I * z₀) (I • sdGerm τ (I * z₀))) := by
  intro k ω Φ
  have ht := table5_S_germ_identities τ z₀
  dsimp only at ht
  have hns := scaleAlgEquiv_S_inv I ht.2.2.2.1
  have hds := scaleAlgEquiv_S_inv I ht.2.2.2.2.1
  have hcs := scaleAlgEquiv_S_inv I ht.2.2.2.2.2.1
  have hnd : (scaleAlgEquiv I I_ne_zero z₀).symm (ndGerm (ModularGroup.S • τ) z₀) =
      cdGerm τ (I * z₀) :=
    (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr ht.2.2.2.2.2.2.1.symm
  have hcd : (scaleAlgEquiv I I_ne_zero z₀).symm (cdGerm (ModularGroup.S • τ) z₀) =
      ndGerm τ (I * z₀) :=
    (scaleAlgEquiv I I_ne_zero z₀).symm_apply_eq.mpr ht.2.2.2.2.2.2.2.1.symm
  have hsd := scaleAlgEquiv_S_inv (-I) ht.2.2.2.2.2.2.2.2.1
  refine ⟨fun x ↦ scaleWittEquiv_apply_of_coords I_ne_zero z₀ _
      (wittNsCsDs_elliptic_apply (ModularGroup.S • τ) z₀) ?_ ?_ ?_ x,
    fun x ↦ scaleWittEquiv_apply_of_coords I_ne_zero z₀ _
      (wittNdCdSd_elliptic_apply (ModularGroup.S • τ) z₀) ?_ ?_ ?_ x⟩
  · rw [map_smul, hcs, smul_smul, smul_smul, UpperHalfPlane.jacobiModulus_S]; congr 1
    dsimp only [ω]; rw [mul_right_comm, Complex.I_mul_I]; ring
  · rw [map_smul, hns, smul_smul, smul_smul, UpperHalfPlane.jacobiCompModulus_S]; congr 1
    dsimp only [k]; rw [mul_right_comm, Complex.I_mul_I]; ring
  · rw [map_smul, hds, smul_smul, smul_smul, UpperHalfPlane.jacobiModulus_S,
      UpperHalfPlane.jacobiCompModulus_S]; congr 1
    dsimp only [k, ω]; rw [mul_right_comm, Complex.I_mul_I]; ring
  · rw [map_neg, smul_neg, hnd, ← neg_smul]
  · rw [map_smul, hcd, smul_smul, Complex.I_mul_I, neg_one_smul]
  · rw [map_smul, hsd, smul_smul, smul_smul]; congr 1
    rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]

/-! #### Section 4.3.2: `T`-Transformation (`τ' = 1 + τ`, `|λ| ∈ (0, ∞)`, `CK_ijtp.tex:551-585`) -/

/-- Theta `T`-transformation identities (`CK_ijtp.tex:556-560`): `Θ₁(u | 1+τ) = √i Θ₁(u | τ)`,
`Θ₂(u | 1+τ) = √i Θ₂(u | τ)`, `Θ₃(u | 1+τ) = Θ₄(u | τ)`, and `Θ₄(u | 1+τ) = Θ₃(u | τ)`, where
`cexp (π i / 4)² = i`. -/
theorem lawdenTheta_T_relations (τ : ℍ) (u : ℂ) :
    let rtI : ℂ := cexp (Real.pi * I / 4)
    rtI ^ 2 = I ∧
      lawdenTheta₁ (ModularGroup.T • τ) u = rtI * lawdenTheta₁ τ u ∧
      lawdenTheta₂ (ModularGroup.T • τ) u = rtI * lawdenTheta₂ τ u ∧
      lawdenTheta₃ (ModularGroup.T • τ) u = lawdenTheta₄ τ u ∧
      lawdenTheta₄ (ModularGroup.T • τ) u = lawdenTheta₃ τ u := by
  intro rtI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [rtI]; rw [sq, ← Complex.exp_add]
    rw [show Real.pi * I / 4 + Real.pi * I / 4 = Real.pi / 2 * I by ring]
    exact Complex.exp_pi_div_two_mul_I
  · rw [lawdenTheta₁_eq_theta11, lawdenTheta₁_eq_theta11, PaperLib.UpperHalfPlane.theta11_T]
    dsimp [rtI]; ring
  · rw [lawdenTheta₂_eq_theta10, lawdenTheta₂_eq_theta10, PaperLib.UpperHalfPlane.theta10_T]
  · rw [lawdenTheta₃_eq_theta00, lawdenTheta₄_eq_theta01, PaperLib.UpperHalfPlane.theta00_T]
  · rw [lawdenTheta₄_eq_theta01, lawdenTheta₃_eq_theta00, PaperLib.UpperHalfPlane.theta01_T]

/-- Transformed moduli under `τ' = 1 + τ` (`CK_ijtp.tex:563-565`):
`λ = (Θ₂(0|τ')/Θ₃(0|τ'))² = i (Θ₂(0|τ)/Θ₄(0|τ))² = i k / k'` and `λ' = 1 / k'`. -/
theorem jacobiModulus_T_lawden (τ : ℍ) :
    let lam := (ModularGroup.T • τ).jacobiModulus
    let lam' := (ModularGroup.T • τ).jacobiCompModulus
    lam = (lawdenTheta₂ (ModularGroup.T • τ) 0 / lawdenTheta₃ (ModularGroup.T • τ) 0) ^ 2 ∧
      lam = I * (lawdenTheta₂ τ 0 / lawdenTheta₄ τ 0) ^ 2 ∧
      lam = I * (τ.jacobiModulus / τ.jacobiCompModulus) ∧
      lam' = (lawdenTheta₄ (ModularGroup.T • τ) 0 / lawdenTheta₃ (ModularGroup.T • τ) 0) ^ 2 ∧
      lam' = (lawdenTheta₃ τ 0 / lawdenTheta₄ τ 0) ^ 2 ∧
      lam' = 1 / τ.jacobiCompModulus := by
  intro lam lam'
  dsimp only [lam, lam']
  have hF := jacobi_lawden_formulas (ModularGroup.T • τ) 0
  have hT := lawdenTheta_T_relations τ 0
  refine ⟨by rw [hF.2.2.2.1, div_pow], ?_, UpperHalfPlane.jacobiModulus_T τ,
    by rw [hF.2.2.2.2, div_pow], ?_, UpperHalfPlane.jacobiCompModulus_T τ⟩
  · rw [hF.2.2.2.1, div_pow, hT.2.2.1, hT.2.2.2.1, mul_pow, hT.1]; ring
  · rw [hF.2.2.2.2, div_pow, hT.2.2.2.2, hT.2.2.2.1]

/-- For `τ = i t` (`t > 0`), `‖λ(T • τ)‖ = k / √(1 - k²)` (`CK_ijtp.tex:570`). -/
theorem norm_jacobiModulus_T_ofImag (t : ℝ) (ht : 0 < t) :
    let k := ((UpperHalfPlane.ofImag t ht).jacobiModulus).re
    ‖(ModularGroup.T • UpperHalfPlane.ofImag t ht).jacobiModulus‖ = k / Real.sqrt (1 - k ^ 2) := by
  intro k
  let τ := UpperHalfPlane.ofImag t ht
  have hk_re : τ.jacobiModulus = (k : ℂ) :=
    Complex.ext rfl (UpperHalfPlane.jacobiModulus_ofImag_im t ht)
  have hk'_re : τ.jacobiCompModulus = (Real.sqrt (1 - k ^ 2) : ℂ) := by
    apply Complex.ext
    · exact UpperHalfPlane.jacobiCompModulus_ofImag_re_eq_sqrt t ht
    · exact UpperHalfPlane.jacobiCompModulus_ofImag_im t ht
  have hkpos : 0 < k := UpperHalfPlane.jacobiModulus_ofImag_re_pos t ht
  have hklt : k < 1 := UpperHalfPlane.jacobiModulus_ofImag_re_lt_one t ht
  have hsqrtpos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [UpperHalfPlane.jacobiModulus_T, norm_mul, Complex.norm_I, one_mul, hk_re, hk'_re,
    norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hkpos, abs_of_pos hsqrtpos]

/-- Surjectivity onto `(0, ∞)` (`CK_ijtp.tex:570`): every positive radius `r > 0` is realized as
`‖λ(T • ofImag t ht)‖ = r` for some `t > 0`. -/
theorem exists_ofImag_norm_jacobiModulus_T_eq {r : ℝ} (hr : 0 < r) :
    ∃ (t : ℝ) (ht : 0 < t),
      ‖(ModularGroup.T • UpperHalfPlane.ofImag t ht).jacobiModulus‖ = r := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr h1r
  let γ : ℝ := r / Real.sqrt (1 + r ^ 2)
  have hγ0 : 0 < γ := div_pos hr hs
  have hγ1 : γ < 1 := (div_lt_one hs).mpr <| by
    have hlt : r ^ 2 < (Real.sqrt (1 + r ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt h1r.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hs.le hlt
  obtain ⟨t, ht, hre, _⟩ := UpperHalfPlane.exists_ofImag_jacobiModulus_eq hγ0 hγ1
  have hk : ((UpperHalfPlane.ofImag t ht).jacobiModulus).re = γ := by
    rw [hre, Complex.ofReal_re]
  refine ⟨t, ht, ?_⟩
  rw [norm_jacobiModulus_T_ofImag t ht, hk]
  have hsub : 1 - γ ^ 2 = 1 / (1 + r ^ 2) := by
    dsimp only [γ]; rw [div_pow, Real.sq_sqrt h1r.le]; field_simp [h1r.ne']; ring
  rw [hsub, Real.sqrt_div (zero_le_one), Real.sqrt_one, div_div_eq_mul_div, div_one]
  dsimp only [γ]; field_simp [hs.ne']

private lemma eventually_T_regular (τ : ℍ) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, τ.IsRegularJacobiPoint z ∧
      τ.jacobiDn z ≠ 0 ∧ τ.jacobiSn z ≠ 0 ∧ τ.jacobiCn z ≠ 0 :=
  (τ.eventually_isRegularJacobiPoint z₀).and
    ((τ.eventually_jacobiDn_ne_zero z₀).and
      ((τ.eventually_jacobiSn_ne_zero z₀).and (τ.eventually_jacobiCn_ne_zero z₀)))

/-- Meromorphic germ `T`-pullback identities (`CK_ijtp.tex:573-582`) under `u = k' * z`:
`sn(k' z; λ) = k' sd(z; k)`, `cn(k' z; λ) = cd(z; k)`, `dn(k' z; λ) = nd(z; k)`, and reciprocally
`sd(k' z; λ) = k' sn(z; k)`, `cd(k' z; λ) = cn(z; k)`, `nd(k' z; λ) = dn(z; k)`. -/
theorem tableT_germ_identities (τ : ℍ) (z₀ : ℂ) :
    let k' := τ.jacobiCompModulus
    let e := scaleAlgEquiv k' τ.jacobiCompModulus_ne_zero z₀
    (e (snGerm (ModularGroup.T • τ) (k' * z₀)) = k' • sdGerm τ z₀) ∧
    (e (cnGerm (ModularGroup.T • τ) (k' * z₀)) = cdGerm τ z₀) ∧
    (e (dnGerm (ModularGroup.T • τ) (k' * z₀)) = ndGerm τ z₀) ∧
    (e (sdGerm (ModularGroup.T • τ) (k' * z₀)) = k' • snGerm τ z₀) ∧
    (e (cdGerm (ModularGroup.T • τ) (k' * z₀)) = cnGerm τ z₀) ∧
    (e (ndGerm (ModularGroup.T • τ) (k' * z₀)) = dnGerm τ z₀) := by
  intro k' e
  have hev := eventually_T_regular τ z₀
  have step : ∀ {fT fτ : ℂ → ℂ} {hfT : MeromorphicAt fT (k' * z₀)} {hfτ : MeromorphicAt fτ z₀}
      {gT : meromorphicGerms ℂ (k' * z₀)} {gτ : meromorphicGerms ℂ z₀},
      gT = meromorphicGerms.mk fT hfT → gτ = meromorphicGerms.mk fτ hfτ →
      (∀ z, τ.IsRegularJacobiPoint z → τ.jacobiDn z ≠ 0 → τ.jacobiSn z ≠ 0 →
        τ.jacobiCn z ≠ 0 → fT (k' * z) = fτ z) →
      e gT = gτ := by
    intro fT fτ hfT hfτ gT gτ hT hτ hid
    rw [hT, hτ]
    exact scaleAlgEquiv_mk k' τ.jacobiCompModulus_ne_zero z₀ hfT hfτ
      (hev.mono fun z ⟨hr, hd, hs, hc⟩ ↦ hid z hr hd hs hc)
  have stepS : ∀ {fT fτ : ℂ → ℂ} {hfT : MeromorphicAt fT (k' * z₀)} {hfτ : MeromorphicAt fτ z₀}
      {gT : meromorphicGerms ℂ (k' * z₀)} {gτ : meromorphicGerms ℂ z₀},
      gT = meromorphicGerms.mk fT hfT → gτ = meromorphicGerms.mk fτ hfτ →
      (∀ z, τ.IsRegularJacobiPoint z → τ.jacobiDn z ≠ 0 → τ.jacobiSn z ≠ 0 →
        τ.jacobiCn z ≠ 0 → fT (k' * z) = k' * fτ z) →
      e gT = k' • gτ := by
    intro fT fτ hfT hfτ gT gτ hT hτ hid
    rw [hT, hτ, ← meromorphicGerms.mk_smul]
    exact scaleAlgEquiv_mk k' τ.jacobiCompModulus_ne_zero z₀ hfT (hfτ.const_smul k')
      (hev.mono fun z ⟨hr, hd, hs, hc⟩ ↦ by simpa [smul_eq_mul] using hid z hr hd hs hc)
  exact ⟨stepS (snGerm_def _ _) (sdGerm_mk _ _) fun z hr hd _ _ ↦ τ.jacobiSn_T hr hd,
    step (cnGerm_def _ _) (cdGerm_mk _ _) fun z hr hd _ _ ↦ τ.jacobiCn_T hr hd,
    step (dnGerm_def _ _) (ndGerm_mk _ _) fun z hr hd _ _ ↦ τ.jacobiDn_T hr hd,
    stepS (sdGerm_mk _ _) (snGerm_def _ _) fun z hr hd _ _ ↦ τ.jacobiSd_T hr hd,
    step (cdGerm_mk _ _) (cnGerm_def _ _) fun z hr hd _ _ ↦ τ.jacobiCd_T hr hd,
    step (ndGerm_mk _ _) (dnGerm_def _ _) fun z hr hd _ _ ↦ τ.jacobiNd_T hr hd⟩

private lemma scaleAlgEquiv_T_symm_sd {τ : ℍ} {z₀ : ℂ} :
    τ.jacobiCompModulus • (scaleAlgEquiv τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero z₀).symm
      (sdGerm τ z₀) = snGerm (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀) := by
  have hk' := τ.jacobiCompModulus_ne_zero
  have ht := (tableT_germ_identities τ z₀).1
  have hinv := (scaleAlgEquiv τ.jacobiCompModulus hk' z₀).symm_apply_eq.mpr ht.symm
  rw [map_smul] at hinv
  rw [← smul_inv_smul₀ hk' (snGerm (ModularGroup.T • τ) _), ← hinv, smul_smul,
    mul_inv_cancel₀ hk', one_smul]

private lemma scaleAlgEquiv_T_symm_cd {τ : ℍ} {z₀ : ℂ} :
    (scaleAlgEquiv τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero z₀).symm (cdGerm τ z₀) =
      cnGerm (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀) :=
  (scaleAlgEquiv _ τ.jacobiCompModulus_ne_zero z₀).symm_apply_eq.mpr
    (tableT_germ_identities τ z₀).2.1.symm

private lemma scaleAlgEquiv_T_symm_nd {τ : ℍ} {z₀ : ℂ} :
    (scaleAlgEquiv τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero z₀).symm (ndGerm τ z₀) =
      dnGerm (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀) :=
  (scaleAlgEquiv _ τ.jacobiCompModulus_ne_zero z₀).symm_apply_eq.mpr
    (tableT_germ_identities τ z₀).2.2.1.symm

/-- Elliptic `T`-pushforward (`CK_ijtp.tex:584`): pushing forward Table 4 Row 1 (`wittNdCdSd`)
along `u = k' * z` yields the `{sn, cn, dn}` elliptic realization at modulus `λ = i k / k'`,
`{-k' dn(u; λ) ∂_u, i k' cn(u; λ) ∂_u, i sn(u; λ) ∂_u}`. -/
theorem scaleWittEquiv_wittNdCdSd_elliptic_T (τ : ℍ) (z₀ : ℂ) :
    (scaleWittEquiv τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero z₀).toLieHom.comp
        (wittNdCdSd .elliptic τ z₀) =
      wittSnCnDnElliptic (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀) := by
  have hk' := τ.jacobiCompModulus_ne_zero
  refine scaleWittEquiv_eq_of_apply hk' z₀ _ _ (wittNdCdSd_elliptic_apply τ z₀)
    (wittSnCnDnElliptic_apply (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀)) ?_ ?_ ?_
  · rw [map_neg, smul_neg, scaleAlgEquiv_T_symm_nd, UpperHalfPlane.jacobiCompModulus_T, one_div,
      inv_inv, neg_smul]
  · rw [map_smul, smul_comm, scaleAlgEquiv_T_symm_cd, smul_smul,
      UpperHalfPlane.jacobiCompModulus_T, one_div, div_inv_eq_mul, mul_comm I _]
  · rw [map_smul, smul_comm, scaleAlgEquiv_T_symm_sd]

/-- Doubly-hyperbolic `T`-pushforward (`CK_ijtp.tex:584`): pushing forward Table 4 Row 4
(`wittNdCdSd .doublyHyperbolic`) along `u = k' * z` yields `wittSnCnDnDoublyHyperbolic` at
modulus `λ = i k / k'`. -/
theorem scaleWittEquiv_wittNdCdSd_doublyHyperbolic_T (τ : ℍ) (z₀ : ℂ) :
    (scaleWittEquiv τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero z₀).toLieHom.comp
        (wittNdCdSd .doublyHyperbolic τ z₀) =
      wittSnCnDnDoublyHyperbolic (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀) := by
  have hk' := τ.jacobiCompModulus_ne_zero
  refine scaleWittEquiv_eq_of_apply hk' z₀ _ _ (wittNdCdSd_doublyHyperbolic_apply τ z₀)
    (wittSnCnDnDoublyHyperbolic_apply (ModularGroup.T • τ) (τ.jacobiCompModulus * z₀)) ?_ ?_ ?_
  · exact scaleAlgEquiv_T_symm_sd
  · rw [map_smul, smul_comm, scaleAlgEquiv_T_symm_nd, smul_smul,
      UpperHalfPlane.jacobiCompModulus_T, one_div, div_inv_eq_mul, mul_comm (-I) _]
  · rw [map_smul, smul_comm, scaleAlgEquiv_T_symm_cd, smul_smul,
      UpperHalfPlane.jacobiCompModulus_T, one_div, div_inv_eq_mul, mul_comm I _]

/-- Hyperbolic and co-hyperbolic `T`-pushforwards of `wittNdCdSd` along `u = k' * z`
(`CK_ijtp.tex:580-584`). -/
theorem scaleWittEquiv_wittNdCdSd_hyp_coHyp_T (τ : ℍ) (z₀ : ℂ) :
    let k' := τ.jacobiCompModulus
    let u₀ := k' * z₀
    let τ' := ModularGroup.T • τ
    let Φ := scaleWittEquiv k' τ.jacobiCompModulus_ne_zero z₀
    (∀ x : NormalizedCKLie ℂ .hyperbolic,
      Φ (wittNdCdSd .hyperbolic τ z₀ x) =
        x.coordJ • meroWittField u₀ (k' • dnGerm τ' u₀) +
        x.coordP₁ • meroWittField u₀ (snGerm τ' u₀) +
        x.coordP₂ • meroWittField u₀ (k' • cnGerm τ' u₀)) ∧
    (∀ x : NormalizedCKLie ℂ .coHyperbolic,
      Φ (wittNdCdSd .coHyperbolic τ z₀ x) =
        x.coordJ • meroWittField u₀ ((I * k') • dnGerm τ' u₀) +
        x.coordP₁ • meroWittField u₀ (I • snGerm τ' u₀) +
        x.coordP₂ • meroWittField u₀ ((-k') • cnGerm τ' u₀)) := by
  intro k' u₀ τ' Φ
  have hk' := τ.jacobiCompModulus_ne_zero
  refine ⟨fun x ↦ scaleWittEquiv_apply_of_coords hk' z₀ _ (wittNdCdSd_hyperbolic_apply τ z₀)
      (by rw [scaleAlgEquiv_T_symm_nd]) scaleAlgEquiv_T_symm_sd (by rw [scaleAlgEquiv_T_symm_cd])
      x,
    fun x ↦ scaleWittEquiv_apply_of_coords hk' z₀ _ (wittNdCdSd_coHyperbolic_apply τ z₀) ?_ ?_ ?_
      x⟩
  · dsimp only [k', u₀, τ']
    rw [map_smul, smul_comm, scaleAlgEquiv_T_symm_nd, smul_smul]
  · rw [map_smul, smul_comm, scaleAlgEquiv_T_symm_sd]
  · rw [map_neg, smul_neg, scaleAlgEquiv_T_symm_cd, neg_smul]

end ModularTransformations

end
end Papers.arxiv_2512_00064
