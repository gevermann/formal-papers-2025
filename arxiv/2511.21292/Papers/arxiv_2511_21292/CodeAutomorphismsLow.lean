module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.Wesemeyer
public import Papers.arxiv_2511_21292.AutomorphismGroup
public import Papers.arxiv_2511_21292.BlockAffineCode
public import Papers.arxiv_2511_21292.CodePlaceX

/-!
# Low-Range, Block-Affine, and Wesemeyer Automorphism Groups for Abdón–Torres Codes

Formalizes Lemma 5.1 and Theorem 5.2 (`\label{prop:5.2}` /
`\label{prop:aut_code_easy}`) of `arXiv:2511.21292v1` unconditionally under standard Lean axioms
using Wesemeyer's theorem (`TauCeti.Divisor.goppaCodeAutHom_bijective_of_wesemeyer`):

1. **Divisor stabilizer and Wesemeyer specialization**: every `k`-automorphism of the Abdón–Torres
   function field over `𝔽_{(2^n)^2}` preserves both `goppaEvalDivisor P` and `m • P_∞`
   (`autStabilizer_abdonTorresCode_eq_top`), and Wesemeyer's theorem yields
   `Aut(C_m) ≃* Aut(F / k)` for `2^n + 1 ≤ m` and `2 * m < (2^n)^3 / 2`.
2. **Trivial and full-symmetric ranges (`m ≤ 2^(n-1) - 1` or `((2^n)^3 + (2^n)^2 - 3*2^n - 2)/2
   ≤ m`)**: `Aut(C_m) ≃* Equiv.Perm ι` (`≃* S_{q^3/2}`).
3. **Block-affine ranges (`2^(n-1) ≤ m ≤ 2^n` or dual interval)**:
   `Aut(C_m) ≃* ((k → Perm (Fin (2^(n-1)))) ⋊ AffinePerm1 k)`.
4. **Wesemeyer range (`2^n + 1 ≤ m ≤ (2^n)^3 / 4 - 1` or dual interval)**:
   `Aut(C_m) ≃* (F ≃ₐ[k] F)`.

## Main declarations

- `Papers.arxiv_2511_21292.wesemeyer_goppaCodePermutationAutEquiv`: Lemma `\label{lem:Wesemeyer}`.
- `IsAbdonTorresCoordinates.autStabilizer_abdonTorresCode_eq_top`,
  `IsAbdonTorresCoordinates.autStabilizer_abdonTorresCode_equiv`,
  `IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_of_wesemeyer`.
- `IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_perm`:
  Theorem `\label{prop:5.2}`(1).
- `IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_blockAffine`:
  Theorem `\label{prop:5.2}`(2).
- `IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_aut_easy`:
  Theorem `\label{prop:5.2}`(3).

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5, Lemma `\label{lem:Wesemeyer}` (`L784–802`) and
  Theorem `\label{prop:5.2}` (`\label{prop:aut_code_easy}`, `L806–872`).

## Formalization Notes

- Proof of Theorem `\label{prop:5.2}`(3) (`L866`): prints `m + A - 1` in the denominator of the
  first line of the `AB(1 + (A-1)/...)` estimate, whereas the theorem statement (`L797`) and
  following bound `q + 1 - A + 1` (`L866`) use `m - A + 1`. The formalization uses `m + 1 - A`
  matching `TauCeti.Divisor.goppaCodeAutHom_bijective_of_wesemeyer` and `m - A + 1` (`L797`).
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

section WesemeyerGeneral

/-- **Lemma 5.1**: Wesemeyer's criterion identifying
`TauCeti.permutationAut (goppaEvalCode hP hG)` with `autStabilizer (goppaEvalDivisor P) (m • P₀)`.
-/
noncomputable def wesemeyer_goppaCodePermutationAutEquiv {k F ι : Type*}
    [Field k] [Finite k] [Field F] [Algebra k F] [Fintype ι]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ} (hA : 0 < A) (hAB : A < B) (hBm : B ≤ m)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    (hbasis : P₀.HasWeightedMonomialBasis A B (x : F) (y : F))
    {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ P₀)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_genus : 2 * genus k F + 2 < Fintype.card ι)
    (hn_deg : 2 * m < Fintype.card ι)
    (hn_beta : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) /
        ((min (A - 1) (sSup {r : ℕ | (y : F) ^ r ∈
          riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)}) : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (hn_ab : (A : ℚ) * (B : ℚ) *
        (1 + ((A - 1 : ℕ) : ℚ) / ((m - A + 1 : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ)) :
    TauCeti.permutationAut (Divisor.goppaEvalCode hP hG) ≃*
      Divisor.autStabilizer (Divisor.goppaEvalDivisor P) ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
  have hB : 0 < B := hA.trans hAB
  have hsup : sSup {r : ℕ | (y : F) ^ r ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)} =
      m / B := Divisor.sSup_pow_mem_riemannRochSpace_eq_div hF hB hy m
  have hm_eq : m + 1 - A = m - A + 1 := by omega
  rw [hsup] at hn_beta
  rw [← hm_eq] at hn_ab
  exact Divisor.goppaCodePermutationAutEquivOfWesemeyer hF hex hg hP₀ hA hAB hBm hx hy hbasis
    hPinj hP hPne hG hn_genus hn_deg hn_beta hn_ab

end WesemeyerGeneral

section CodeCongrHelpers

private lemma mem_map_funCongrLeft_iff {k α β : Type*} [Field k] (p : α ≃ β)
    (C : LinearCode k α) (u : β → k) :
    u ∈ C.map (LinearEquiv.funCongrLeft k k p.symm : (α → k) →ₗ[k] (β → k)) ↔
      (u ∘ p) ∈ C := by
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ ?_, fun hu ↦ ⟨u ∘ p, hu, by ext q; simp⟩⟩
  rw [show u ∘ p = v by ext i; have hi := congrFun hvu (p i); simp at hi; exact hi.symm]
  exact hv

private noncomputable def permutationAutMapFunCongrLeft {k α β : Type*} [Field k]
    (p : α ≃ β) (C : LinearCode k α) :
    TauCeti.permutationAut C ≃*
      TauCeti.permutationAut
        (C.map (LinearEquiv.funCongrLeft k k p.symm : (α → k) →ₗ[k] (β → k))) :=
  (LinearCode.permutationAutEquivPerm C).trans <|
    (MulEquiv.ofBijective
      ({ toFun e := ⟨p.permCongr e.1, by
           rw [LinearCode.mem_codePermSubgroup_iff_forall]
           intro w
           have hw := (LinearCode.mem_codePermSubgroup_iff_forall C e.1).mp e.2 (w ∘ p)
           rw [mem_map_funCongrLeft_iff, mem_map_funCongrLeft_iff]
           have hsimp : (fun x ↦ w ((p.permCongr e.1).symm (p x))) =
               (fun x ↦ w (p (e.1.symm x))) := funext fun x ↦ congrArg w <|
             (p.permCongr e.1).symm_apply_eq.mpr (by simp [Equiv.permCongr_apply])
           change (fun x ↦ w ((p.permCongr e.1).symm (p x))) ∈ C ↔ (fun x ↦ w (p x)) ∈ C
           rw [hsimp]
           exact hw⟩
         map_one' := Subtype.ext (by ext q; simp)
         map_mul' _ _ := Subtype.ext (by ext q; simp) } :
        LinearCode.codePermSubgroup C →*
          LinearCode.codePermSubgroup
            (C.map (LinearEquiv.funCongrLeft k k p.symm : (α → k) →ₗ[k] (β → k))))
      ⟨fun _ _ h ↦ Subtype.ext <| (Equiv.permCongr p).injective (congrArg Subtype.val h),
       fun e' ↦ by
         refine ⟨⟨p.symm.permCongr e'.1, ?_⟩, Subtype.ext <| by ext q; simp⟩
         rw [LinearCode.mem_codePermSubgroup_iff_forall]
         intro v
         have hw := (LinearCode.mem_codePermSubgroup_iff_forall _ e'.1).mp e'.2 (v ∘ p.symm)
         rw [mem_map_funCongrLeft_iff, mem_map_funCongrLeft_iff] at hw
         have hsimp : (fun x ↦ v ((p.symm.permCongr e'.1).symm x)) =
             (fun x ↦ v (p.symm (e'.1.symm (p x)))) := funext fun x ↦ congrArg v <|
           (p.symm.permCongr e'.1).symm_apply_eq.mpr (by simp [Equiv.permCongr_apply])
         change (fun x ↦ v ((p.symm.permCongr e'.1).symm x)) ∈ C ↔ v ∈ C
         rw [hsimp]
         simpa [Function.comp_def] using hw⟩).trans
    (LinearCode.permutationAutEquivPerm _).symm

end CodeCongrHelpers

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

section LowCodeHelpers

private lemma abdonTorresCode_eq_span_const {ι : Type*} {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace) {m : ℕ}
    (hm : m < 2 ^ (n - 1)) :
    h.abdonTorresCode hP hPne m = Submodule.span k {fun _ : ι ↦ (1 : k)} := by
  have hrr := h.riemannRochSpace_inftyPlace_of_lt hm
  have hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]
  ext v
  rw [h.abdonTorresCode_def, h.onePointCode_def, Divisor.mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨f, rfl⟩
    have hf : f.1 ∈ Submodule.span k {(1 : F)} := hrr ▸ f.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
    have hc' : f.1 = algebraMap k F c := by simpa [Algebra.smul_def] using hc.symm
    refine Submodule.mem_span_singleton.mpr ⟨c, funext fun i ↦ ?_⟩
    rw [Divisor.goppaEvalLinearMap_apply]
    have hsub : (⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) f.2⟩ :
        (P i).integers) = algebraMap k (P i).integers c :=
      Subtype.ext (by rw [(P i).coe_algebraMap_constants]; exact hc')
    rw [hsub, Place.evalAtRational_algebraMap, Pi.smul_apply, smul_eq_mul, mul_one]
  · intro hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have h1_mem : (1 : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      one_mem_riemannRochSpace_iff.mpr <| WeilDivisor.le_iff.mpr fun Q ↦ by
        rw [WeilDivisor.coeff_zsmul]
        change (0 : ℤ) ≤ _
        rcases eq_or_ne Q h.inftyPlace with rfl | hQ
        · rw [WeilDivisor.coeff_ofPoint_self, mul_one]; exact Int.natCast_nonneg m
        · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero]
    have hc_mem : algebraMap k F c ∈
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      rw [← mul_one (algebraMap k F c), ← Algebra.smul_def]
      exact Submodule.smul_mem _ c h1_mem
    refine ⟨⟨algebraMap k F c, hc_mem⟩, funext fun i ↦ ?_⟩
    rw [Divisor.goppaEvalLinearMap_apply]
    have hsub : (⟨algebraMap k F c, Divisor.mem_integers_of_mem_riemannRochSpace
        (hcoeff i) hc_mem⟩ : (P i).integers) = algebraMap k (P i).integers c :=
      Subtype.ext ((P i).coe_algebraMap_constants c).symm
    rw [hsub, Place.evalAtRational_algebraMap, Pi.smul_apply, smul_eq_mul, mul_one]

private lemma mem_riemannRochSpace_inftyPlace_two_pow_iff {f : F} :
    f ∈ riemannRochSpace (((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) ↔
      ∃ c₀ c₁ c₂ : k,
        f = algebraMap k F c₀ + algebraMap k F c₁ * x + algebraMap k F c₂ * x ^ 2 := by
  rw [h.riemannRochSpace_inftyPlace_two_pow, Submodule.mem_span_insert]
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c₀, _, ⟨c₁, _, ⟨c₂, rfl⟩, rfl⟩, rfl⟩
    refine ⟨c₀, c₁, c₂, ?_⟩
    simp only [Algebra.smul_def, mul_one]; ring
  · rintro ⟨c₀, c₁, c₂, rfl⟩
    refine ⟨c₀, algebraMap k F c₁ * x + algebraMap k F c₂ * x ^ 2,
      ⟨c₁, algebraMap k F c₂ * x ^ 2, ⟨c₂, by rw [Algebra.smul_def]⟩,
        by rw [Algebra.smul_def]⟩,
      by simp only [Algebra.smul_def, mul_one]; ring⟩

end LowCodeHelpers

section FiniteFieldCodeAut

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

/-- Over `𝔽_{(2^n)^2}`, every `k`-automorphism of `F` stabilizes both `goppaEvalDivisor P` and
`m • P_∞` for any enumeration `P` of all finite rational places. -/
theorem autStabilizer_abdonTorresCode_eq_top {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (m : ℤ) :
    Divisor.autStabilizer (Divisor.goppaEvalDivisor P)
        (m • WeilDivisor.ofPoint h.inftyPlace) = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rw [Divisor.mem_autStabilizer_iff]
  refine ⟨?_, ?_⟩
  · rw [Divisor.goppaEvalDivisor_def, Finset.smul_sum]
    simp_rw [WeilDivisor.smul_ofPoint]
    have hsmul_ne : ∀ i : ι, σ • P i ≠ h.inftyPlace := fun i heq ↦ hPne i <| by
      have := congrArg (σ⁻¹ • ·) heq
      rwa [inv_smul_smul, h.smul_inftyPlace hk σ⁻¹] at this
    let f : ι → ι := fun i ↦
      Classical.choose (hPsurj (σ • P i) (by rw [Place.degree_smul, hP i]) (hsmul_ne i))
    have hf_spec : ∀ i, P (f i) = σ • P i := fun i ↦
      Classical.choose_spec (hPsurj (σ • P i) (by rw [Place.degree_smul, hP i]) (hsmul_ne i))
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ hPinj <| by
      have h1 : σ • P i₁ = σ • P i₂ := by rw [← hf_spec i₁, ← hf_spec i₂, heq]
      exact MulAction.injective σ h1
    exact Fintype.sum_bijective f (Finite.injective_iff_bijective.mp hf_inj) _ _
      fun i ↦ congrArg WeilDivisor.ofPoint (hf_spec i).symm
  · rw [smul_comm, WeilDivisor.smul_ofPoint, h.smul_inftyPlace hk σ]

/-- Canonical identification `autStabilizer (goppaEvalDivisor P) (m • P_∞) ≃* (F ≃ₐ[k] F)`
when `P` enumerates all finite rational places of the Abdón–Torres function field over
`𝔽_{(2^n)^2}`. -/
noncomputable def autStabilizer_abdonTorresCode_equiv {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (m : ℤ) :
    Divisor.autStabilizer (Divisor.goppaEvalDivisor P)
        (m • WeilDivisor.ofPoint h.inftyPlace) ≃* (F ≃ₐ[k] F) :=
  (MulEquiv.subgroupCongr (h.autStabilizer_abdonTorresCode_eq_top hk hPinj hP hPne hPsurj m)).trans
    Subgroup.topEquiv

/-- **Wesemeyer's theorem specialized to Abdón–Torres codes**: for `2^n + 1 ≤ m` and
`2 * m < (2^n)^3 / 2`, `Aut(C_m) ≃* (F ≃ₐ[k] F)`. -/
noncomputable def abdonTorresCode_permutationAutEquiv_of_wesemeyer {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm_lo : 2 ^ n + 1 ≤ m) (hm_ub : 2 * m < (2 ^ n) ^ 3 / 2) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F) := by
  set A := 2 ^ (n - 1)
  set B := 2 ^ n + 1
  set N := (2 ^ n) ^ 3 / 2
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hB_eq : B = 2 * A + 1 := by dsimp only [B]; rw [h2n]
  have hN_eq : N = 4 * A ^ 3 := by
    dsimp only [N]; rw [h2n, show (2 * A) ^ 3 = 2 * (4 * A ^ 3) by ring, Nat.mul_div_right _
      (by decide)]
  have hgen_eq : genus k F = A * (A - 1) := by
    rw [h.genus_eq, h2n]
    have hmul : 2 * A * (2 * A - 2) = 4 * (A * (A - 1)) := by
      zify [show 1 ≤ A by omega, show 2 ≤ 2 * A by omega]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hgen_pos : 0 < genus k F := by rw [hgen_eq]; exact Nat.mul_pos (by omega) (by omega)
  have hcard : Fintype.card ι = N := h.card_enum_eq hk hPinj hP hPne hPsurj
  set xU : Fˣ := Units.mk0 x h.transcendental_x.ne_zero
  set yU : Fˣ := Units.mk0 y h.transcendental_y.ne_zero
  have hpx : Divisor.poles h.isFunctionField xU = (A : ℤ) • WeilDivisor.ofPoint h.inftyPlace := by
    simpa [xU, A] using h.poles_x
  have hpy : Divisor.poles h.isFunctionField yU = (B : ℤ) • WeilDivisor.ofPoint h.inftyPlace := by
    simpa [yU, B] using h.poles_y
  have hbasis : h.inftyPlace.HasWeightedMonomialBasis A B (xU : F) (yU : F) :=
    h.hasWeightedMonomialBasis_inftyPlace
  have hn_genus : 2 * genus k F + 2 < Fintype.card ι := by
    rw [hcard, hN_eq, hgen_eq]
    have hle : 2 * (A * (A - 1)) ≤ 2 * A ^ 2 := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left A (Nat.sub_le A 1) |>.trans (by rw [sq]))
    have hA3 : 2 * A ^ 2 + 2 < 4 * A ^ 3 := by nlinarith
    omega
  have hn_deg : 2 * m < Fintype.card ι := by rw [hcard]; exact hm_ub
  have hn_beta : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ) := by
    have h1_div : 1 ≤ m / B :=
      (Nat.le_div_iff_mul_le (by positivity : 0 < B)).mpr (by simpa using hm_lo)
    have hmin : (1 : ℚ) ≤ ((min (A - 1) (m / B) : ℕ) : ℚ) := by
      exact_mod_cast le_min (by omega : 1 ≤ A - 1) h1_div
    have hdiv : ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ) ≤ ((A - 1 : ℕ) : ℚ) :=
      div_le_self (by positivity) hmin
    have hmul_le : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ)) ≤
        (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) (by positivity)
    have hnat_lt : A * (B + (A - 1)) < Fintype.card ι := by
      rw [hcard, hN_eq, hB_eq, show 2 * A + 1 + (A - 1) = 3 * A by omega]
      nlinarith
    exact hmul_le.trans_lt (by exact_mod_cast hnat_lt)
  have hn_ab : (A : ℚ) * (B : ℚ) * (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ) := by
    have hle : A - 1 ≤ m + 1 - A := by omega
    have hdiv : ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
    have hmul_le : (A : ℚ) * (B : ℚ) * (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) ≤
        (A : ℚ) * (B : ℚ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hdiv]) (by positivity)
    have hnat_lt : 2 * A * B < Fintype.card ι := by
      rw [hcard, hN_eq, hB_eq]; nlinarith
    calc (A : ℚ) * (B : ℚ) * (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ))
        ≤ (A : ℚ) * (B : ℚ) * 2 := hmul_le
      _ = ((2 * A * B : ℕ) : ℚ) := by push_cast; ring
      _ < (Fintype.card ι : ℚ) := by exact_mod_cast hnat_lt
  have hcoeff : ∀ i : ι, (((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) : Divisor k F).coeff
      (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]
  refine (MulEquiv.subgroupCongr (congrArg TauCeti.permutationAut ?_)).trans
    ((Divisor.goppaCodePermutationAutEquivOfWesemeyer h.isFunctionField h.isIntegrallyClosedIn
        hgen_pos h.degree_inftyPlace (Nat.two_pow_pos _) (by omega) hm_lo hpx hpy hbasis hPinj hP
        hPne hcoeff hn_genus hn_deg hn_beta hn_ab).trans
      (h.autStabilizer_abdonTorresCode_equiv hk hPinj hP hPne hPsurj m))
  rw [h.abdonTorresCode_def, h.onePointCode_def]

/-- **Theorem 5.2(1) (`\label{prop:5.2}` / `\label{prop:aut_code_easy}`)**:
When `0 ≤ m ≤ 2^(n-1) - 1` or `((2^n)^3 + (2^n)^2 - 3 * 2^n - 2) / 2 ≤ m`, the permutation
automorphism group `TauCeti.permutationAut (h.abdonTorresCode hP hPne m)` is isomorphic to the full
symmetric group `Equiv.Perm ι` (`|ι| = (2^n)^3 / 2`). -/
noncomputable def abdonTorresCode_permutationAutEquiv_perm {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) {m : ℕ}
    (hm : m ≤ 2 ^ (n - 1) - 1 ∨ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 2) / 2 ≤ m) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* Equiv.Perm ι := by
  have hA2 : 2 ≤ 2 ^ (n - 1) := two_le_two_pow_pred h.two_le
  by_cases hm_lo : m ≤ 2 ^ (n - 1) - 1
  · have hm_lt : m < 2 ^ (n - 1) := by omega
    exact (MulEquiv.subgroupCongr
      (congrArg TauCeti.permutationAut (h.abdonTorresCode_eq_span_const hP hPne hm_lt))).trans
      (LinearCode.permutationAutSpanConstEquivPerm k ι)
  · have hm_hi : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 2) / 2 ≤ m := hm.resolve_left hm_lo
    by_cases hgt : dualParam n < m
    · exact (MulEquiv.subgroupCongr
        (congrArg TauCeti.permutationAut (by
          rw [h.abdonTorresCode_def]
          exact h.onePointCode_eq_top_of_gt_dualParam hk hPinj hP hPne hPsurj
            (by exact_mod_cast hgt)))).trans
        (LinearCode.permutationAutTopEquivPerm k ι)
    · have hm_le : m ≤ dualParam n := by omega
      set A := 2 ^ (n - 1)
      have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
      have hM : dualParam n = 4 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 :=
        dualParam_eq_of_two_le h.two_le
      have hlb : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 2) / 2 =
          4 * A ^ 3 + 2 * A ^ 2 - 3 * A - 1 := by
        rw [h2n, Nat.sub_sub, Nat.sub_sub]
        have h1 : 3 * (2 * A) + 2 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by nlinarith
        have h2 : 3 * A + 1 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by nlinarith
        have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (3 * (2 * A) + 2) =
            2 * (4 * A ^ 3 + 2 * A ^ 2 - (3 * A + 1)) := by
          zify [h1, h2]; ring
        rw [hmul, Nat.mul_div_right _ (by decide)]
      rw [hlb] at hm_hi
      set m' := dualParam n - m
      have hm'_lt : m' < 2 ^ (n - 1) := by dsimp only [m']; rw [hM]; omega
      have hdual_eq : TauCeti.permutationAut (h.abdonTorresCode hP hPne m) =
          TauCeti.permutationAut (h.abdonTorresCode hP hPne m') := by
        rw [h.abdonTorresCode_def, h.abdonTorresCode_def,
          show (m' : ℤ) = (dualParam n : ℤ) - (m : ℤ) from Nat.cast_sub hm_le]
        exact h.permutationAut_onePointCode_dual hk hPinj hP hPne hPsurj (m : ℤ)
      exact (MulEquiv.subgroupCongr hdual_eq).trans
        ((MulEquiv.subgroupCongr (congrArg TauCeti.permutationAut
          (h.abdonTorresCode_eq_span_const hP hPne hm'_lt))).trans
          (LinearCode.permutationAutSpanConstEquivPerm k ι))

private noncomputable def placeXProdEquiv [DecidableEq k] {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    ι ≃ k × Fin (2 ^ (n - 1)) :=
  let fibEquiv (a : k) : {i : ι // h.placeX hk hP hPne i = a} ≃ Fin (2 ^ (n - 1)) :=
    Fintype.equivFinOfCardEq <| by
      rw [Fintype.card_subtype, h.card_filter_placeX_eq hk hPinj hP hPne hPsurj a]
  (Equiv.sigmaFiberEquiv (h.placeX hk hP hPne)).symm.trans
    ((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaEquivProd k (Fin (2 ^ (n - 1)))))

private lemma placeXProdEquiv_fst [DecidableEq k] {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (i : ι) :
    (h.placeXProdEquiv hk hPinj hP hPne hPsurj i).1 = h.placeX hk hP hPne i := rfl

private lemma eval_x_at_place {ι : Type*} {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (i : ι) (hxP : x ∈ (P i).integers) :
    (P i).evalAtRational (hP i) ⟨x, hxP⟩ = h.placeX hk hP hPne i := by
  obtain ⟨b, hb, hPi⟩ := h.placeX_spec hk hP hPne i
  have hcong := Place.evalAtRational_congr hPi (hP i) (h.degree_affinePlace hk hb) hxP
    (h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb))
  exact hcong.trans (h.evalAtRational_affinePlace_x hk hb)

private lemma abdonTorresCode_map_placeXProdEquiv_half [DecidableEq k] {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m < 2 ^ n) :
    (h.abdonTorresCode hP hPne m).map (LinearEquiv.funCongrLeft k k
        (h.placeXProdEquiv hk hPinj hP hPne hPsurj).symm :
        (ι → k) →ₗ[k] ((k × Fin (2 ^ (n - 1))) → k)) =
      blockAffineCode1 k (Fin (2 ^ (n - 1))) := by
  set p := h.placeXProdEquiv hk hPinj hP hPne hPsurj
  have hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]
  ext v
  rw [mem_map_funCongrLeft_iff, mem_blockAffineCode1_iff, h.abdonTorresCode_def,
    h.onePointCode_def, Divisor.mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨c₁, c₀, hf_eq⟩ := (h.mem_riemannRochSpace_inftyPlace_half_iff hm1 hm2).mp f.2
    refine ⟨c₀, c₁, fun q ↦ ?_⟩
    have hq := congrFun hf (p.symm q)
    rw [Function.comp_apply, p.apply_symm_apply, Divisor.goppaEvalLinearMap_apply] at hq
    have hxP := h.x_mem_integers_of_ne_inftyPlace (hPne (p.symm q))
    have hsub : (⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff (p.symm q)) f.2⟩ :
        (P (p.symm q)).integers) =
        algebraMap k (P (p.symm q)).integers c₁ * ⟨x, hxP⟩ +
          algebraMap k (P (p.symm q)).integers c₀ := Subtype.ext <| by
      change f.1 = (algebraMap k (P (p.symm q)).integers c₁ : F) * x +
        (algebraMap k (P (p.symm q)).integers c₀ : F)
      rw [Place.coe_algebraMap_constants, Place.coe_algebraMap_constants]; exact hf_eq
    rw [hsub, map_add, map_mul, Place.evalAtRational_algebraMap,
      Place.evalAtRational_algebraMap, h.eval_x_at_place hk hP hPne (p.symm q) hxP,
      ← h.placeXProdEquiv_fst hk hPinj hP hPne hPsurj (p.symm q), p.apply_symm_apply] at hq
    rw [← hq]; ring
  · rintro ⟨c₀, c₁, hv⟩
    have hf_mem : algebraMap k F c₁ * x + algebraMap k F c₀ ∈
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      (h.mem_riemannRochSpace_inftyPlace_half_iff hm1 hm2).mpr ⟨c₁, c₀, rfl⟩
    refine ⟨⟨algebraMap k F c₁ * x + algebraMap k F c₀, hf_mem⟩, funext fun i ↦ ?_⟩
    rw [Divisor.goppaEvalLinearMap_apply, Function.comp_apply, hv (p i),
      h.placeXProdEquiv_fst hk hPinj hP hPne hPsurj i]
    have hxP := h.x_mem_integers_of_ne_inftyPlace (hPne i)
    have hsub : (⟨algebraMap k F c₁ * x + algebraMap k F c₀,
        Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hf_mem⟩ : (P i).integers) =
        algebraMap k (P i).integers c₁ * ⟨x, hxP⟩ +
          algebraMap k (P i).integers c₀ := Subtype.ext <| by
      change algebraMap k F c₁ * x + algebraMap k F c₀ =
        (algebraMap k (P i).integers c₁ : F) * x + (algebraMap k (P i).integers c₀ : F)
      rw [Place.coe_algebraMap_constants, Place.coe_algebraMap_constants]
    rw [hsub, map_add, map_mul, Place.evalAtRational_algebraMap,
      Place.evalAtRational_algebraMap, h.eval_x_at_place hk hP hPne i hxP]; ring

private lemma abdonTorresCode_map_placeXProdEquiv_two_pow [DecidableEq k] {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    (h.abdonTorresCode hP hPne (2 ^ n)).map (LinearEquiv.funCongrLeft k k
        (h.placeXProdEquiv hk hPinj hP hPne hPsurj).symm :
        (ι → k) →ₗ[k] ((k × Fin (2 ^ (n - 1))) → k)) =
      blockAffineCode2 k (Fin (2 ^ (n - 1))) := by
  set p := h.placeXProdEquiv hk hPinj hP hPne hPsurj
  have hcoeff : ∀ i : ι, (((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0 :=
    fun i ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]
  ext v
  rw [mem_map_funCongrLeft_iff, mem_blockAffineCode2_iff, h.abdonTorresCode_def,
    h.onePointCode_def, Divisor.mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨c₀, c₁, c₂, hf_eq⟩ := h.mem_riemannRochSpace_inftyPlace_two_pow_iff.mp f.2
    refine ⟨c₀, c₁, c₂, fun q ↦ ?_⟩
    have hq := congrFun hf (p.symm q)
    rw [Function.comp_apply, p.apply_symm_apply, Divisor.goppaEvalLinearMap_apply] at hq
    have hxP := h.x_mem_integers_of_ne_inftyPlace (hPne (p.symm q))
    have hsub : (⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff (p.symm q)) f.2⟩ :
        (P (p.symm q)).integers) =
        algebraMap k (P (p.symm q)).integers c₀ +
          algebraMap k (P (p.symm q)).integers c₁ * ⟨x, hxP⟩ +
          algebraMap k (P (p.symm q)).integers c₂ * ⟨x, hxP⟩ ^ 2 := Subtype.ext <| by
      change f.1 = (algebraMap k (P (p.symm q)).integers c₀ : F) +
        (algebraMap k (P (p.symm q)).integers c₁ : F) * x +
        (algebraMap k (P (p.symm q)).integers c₂ : F) *
          ((⟨x, hxP⟩ ^ 2 : (P (p.symm q)).integers) : F)
      rw [Place.coe_algebraMap_constants, Place.coe_algebraMap_constants,
        Place.coe_algebraMap_constants, SubmonoidClass.coe_pow]; exact hf_eq
    rw [hsub, map_add, map_add, map_mul, map_mul, map_pow, Place.evalAtRational_algebraMap,
      Place.evalAtRational_algebraMap, Place.evalAtRational_algebraMap,
      h.eval_x_at_place hk hP hPne (p.symm q) hxP,
      ← h.placeXProdEquiv_fst hk hPinj hP hPne hPsurj (p.symm q), p.apply_symm_apply] at hq
    exact hq.symm
  · rintro ⟨c₀, c₁, c₂, hv⟩
    have hf_mem : algebraMap k F c₀ + algebraMap k F c₁ * x + algebraMap k F c₂ * x ^ 2 ∈
        riemannRochSpace (((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      h.mem_riemannRochSpace_inftyPlace_two_pow_iff.mpr ⟨c₀, c₁, c₂, rfl⟩
    refine ⟨⟨algebraMap k F c₀ + algebraMap k F c₁ * x + algebraMap k F c₂ * x ^ 2, hf_mem⟩,
      funext fun i ↦ ?_⟩
    rw [Divisor.goppaEvalLinearMap_apply, Function.comp_apply, hv (p i),
      h.placeXProdEquiv_fst hk hPinj hP hPne hPsurj i]
    have hxP := h.x_mem_integers_of_ne_inftyPlace (hPne i)
    have hsub : (⟨algebraMap k F c₀ + algebraMap k F c₁ * x + algebraMap k F c₂ * x ^ 2,
        Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hf_mem⟩ : (P i).integers) =
        algebraMap k (P i).integers c₀ + algebraMap k (P i).integers c₁ * ⟨x, hxP⟩ +
          algebraMap k (P i).integers c₂ * ⟨x, hxP⟩ ^ 2 := Subtype.ext <| by
      change algebraMap k F c₀ + algebraMap k F c₁ * x + algebraMap k F c₂ * x ^ 2 =
        (algebraMap k (P i).integers c₀ : F) + (algebraMap k (P i).integers c₁ : F) * x +
        (algebraMap k (P i).integers c₂ : F) * ((⟨x, hxP⟩ ^ 2 : (P i).integers) : F)
      rw [Place.coe_algebraMap_constants, Place.coe_algebraMap_constants,
        Place.coe_algebraMap_constants, SubmonoidClass.coe_pow]
    rw [hsub, map_add, map_add, map_mul, map_mul, map_pow, Place.evalAtRational_algebraMap,
      Place.evalAtRational_algebraMap, Place.evalAtRational_algebraMap,
      h.eval_x_at_place hk hP hPne i hxP]

private noncomputable def abdonTorresCode_permutationAutEquiv_blockAffine_low {ι : Type*}
    [Fintype ι] {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m ≤ 2 ^ n) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃*
      ((k → Equiv.Perm (Fin (2 ^ (n - 1)))) ⋊[blockAffineAction k (Fin (2 ^ (n - 1)))]
        AffinePerm1 k) := by
  classical
  let _ : Nonempty (Fin (2 ^ (n - 1))) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  set p := h.placeXProdEquiv hk hPinj hP hPne hPsurj
  have hk5 : 5 ≤ Nat.card k := by
    have h4 : 4 ≤ 2 ^ n := two_pow_ge_four h.two_le
    rw [hk]; nlinarith
  by_cases hm_eq : m = 2 ^ n
  · subst hm_eq
    exact (permutationAutMapFunCongrLeft p (h.abdonTorresCode hP hPne (2 ^ n))).trans
      ((MulEquiv.subgroupCongr (congrArg TauCeti.permutationAut
        (h.abdonTorresCode_map_placeXProdEquiv_two_pow hk hPinj hP hPne hPsurj))).trans
        (permutationAutBlockAffineCode2Equiv k (Fin (2 ^ (n - 1))) hk5))
  · have hm_lt : m < 2 ^ n := lt_of_le_of_ne hm2 hm_eq
    exact (permutationAutMapFunCongrLeft p (h.abdonTorresCode hP hPne m)).trans
      ((MulEquiv.subgroupCongr (congrArg TauCeti.permutationAut
        (h.abdonTorresCode_map_placeXProdEquiv_half hk hPinj hP hPne hPsurj hm1 hm_lt))).trans
        (permutationAutBlockAffineCode1Equiv k (Fin (2 ^ (n - 1)))))

/-- **Theorem 5.2(2) (`\label{prop:5.2}` / `\label{prop:aut_code_easy}`)**:
When `2^(n-1) ≤ m ≤ 2^n` or
`((2^n)^3 + (2^n)^2 - 4 * 2^n - 4) / 2 ≤ m ≤ ((2^n)^3 + (2^n)^2 - 3 * 2^n - 4) / 2`, the
permutation automorphism group `TauCeti.permutationAut (h.abdonTorresCode hP hPne m)` is
isomorphic to `(k → Perm (Fin (2^(n-1)))) ⋊ AffinePerm1 k` (`Aff₁(𝔽_{q^2}) ⋊ (S_{q/2})^{q^2}`). -/
noncomputable def abdonTorresCode_permutationAutEquiv_blockAffine {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) {m : ℕ}
    (hm : (2 ^ (n - 1) ≤ m ∧ m ≤ 2 ^ n) ∨
      (((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 ≤ m ∧
        m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2)) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃*
      ((k → Equiv.Perm (Fin (2 ^ (n - 1)))) ⋊[blockAffineAction k (Fin (2 ^ (n - 1)))]
        AffinePerm1 k) := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hlb : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 2 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 4 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by nlinarith
    have h2 : 4 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by nlinarith
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 4) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 2)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  by_cases hm_lo : m ≤ 2 ^ n
  · have hpair : 2 ^ (n - 1) ≤ m ∧ m ≤ 2 ^ n := hm.resolve_right fun hhi ↦ by
      have h1 : 4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 2 ≤ m := hlb ▸ hhi.1
      have hA_sq : 4 ≤ A ^ 2 := by nlinarith
      have h2 : 2 * A < 4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 2 := by
        have : 8 * A ≤ 4 * A ^ 3 := by nlinarith
        omega
      omega
    exact h.abdonTorresCode_permutationAutEquiv_blockAffine_low hk hPinj hP hPne hPsurj
      hpair.1 hpair.2
  · have hpair : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 ≤ m ∧
        m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2 :=
      hm.resolve_left fun hlo ↦ hm_lo hlo.2
    have hM : dualParam n = 4 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 :=
      dualParam_eq_of_two_le h.two_le
    have hub : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2 =
        4 * A ^ 3 + 2 * A ^ 2 - 3 * A - 2 := by
      rw [h2n, Nat.sub_sub, Nat.sub_sub]
      have h1 : 3 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by nlinarith
      have h2 : 3 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by nlinarith
      have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (3 * (2 * A) + 4) =
          2 * (4 * A ^ 3 + 2 * A ^ 2 - (3 * A + 2)) := by
        zify [h1, h2]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    have hm1 : 4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 2 ≤ m := hlb ▸ hpair.1
    have hm2 : m ≤ 4 * A ^ 3 + 2 * A ^ 2 - 3 * A - 2 := hub ▸ hpair.2
    have hm_le : m ≤ dualParam n := by rw [hM]; omega
    set m' := dualParam n - m
    have hm'1 : 2 ^ (n - 1) ≤ m' := by dsimp only [m']; rw [hM]; omega
    have hm'2 : m' ≤ 2 ^ n := by dsimp only [m']; rw [hM, h2n]; omega
    have hdual_eq : TauCeti.permutationAut (h.abdonTorresCode hP hPne m) =
        TauCeti.permutationAut (h.abdonTorresCode hP hPne m') := by
      rw [h.abdonTorresCode_def, h.abdonTorresCode_def,
        show (m' : ℤ) = (dualParam n : ℤ) - (m : ℤ) from Nat.cast_sub hm_le]
      exact h.permutationAut_onePointCode_dual hk hPinj hP hPne hPsurj (m : ℤ)
    exact (MulEquiv.subgroupCongr hdual_eq).trans
      (h.abdonTorresCode_permutationAutEquiv_blockAffine_low hk hPinj hP hPne hPsurj hm'1 hm'2)

/-- **Theorem 5.2(3) (`\label{prop:5.2}` / `\label{prop:aut_code_easy}`)**:
When `2^n + 1 ≤ m ≤ (2^n)^3 / 4 - 1` or
`((2^n)^3 + 2 * (2^n)^2 - 4 * 2^n - 4) / 4 ≤ m ≤ ((2^n)^3 + (2^n)^2 - 4 * 2^n - 6) / 2`,
`TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F)`. -/
noncomputable def abdonTorresCode_permutationAutEquiv_aut_easy {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) {m : ℕ}
    (hm : (2 ^ n + 1 ≤ m ∧ m ≤ (2 ^ n) ^ 3 / 4 - 1) ∨
      (((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 4 ≤ m ∧
        m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2)) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F) := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
  have hA_cu : 4 * A ≤ A ^ 3 := by
    rw [show A ^ 3 = A ^ 2 * A by ring]; exact Nat.mul_le_mul_right A hA_sq
  have h2A_sq : 2 * A ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right A hA2
  have h2A2_A3 : 2 * A ^ 2 ≤ A ^ 3 := by
    rw [show A ^ 3 = A * A ^ 2 by ring]; exact Nat.mul_le_mul_right _ hA2
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hcube2 : (2 ^ n) ^ 3 / 2 = 4 * A ^ 3 := by
    rw [h2n, show (2 * A) ^ 3 = 2 * (4 * A ^ 3) by ring, Nat.mul_div_right _ (by decide)]
  have hcube4 : (2 ^ n) ^ 3 / 4 = 2 * A ^ 3 := by
    rw [h2n, show (2 * A) ^ 3 = 4 * (2 * A ^ 3) by ring, Nat.mul_div_right _ (by decide)]
  have hlb : ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 4 =
      2 * A ^ 3 + 2 * A ^ 2 - 2 * A - 1 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 4 * (2 * A) + 4 ≤ (2 * A) ^ 3 + 2 * (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 2 * A + 1 ≤ 2 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + 2 * (2 * A) ^ 2 - (4 * (2 * A) + 4) =
        4 * (2 * A ^ 3 + 2 * A ^ 2 - (2 * A + 1)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  by_cases hm_lo : m ≤ (2 ^ n) ^ 3 / 4 - 1
  · have hpair : 2 ^ n + 1 ≤ m ∧ m ≤ (2 ^ n) ^ 3 / 4 - 1 := hm.resolve_right fun hhi ↦ by
      have h1 : 2 * A ^ 3 + 2 * A ^ 2 - 2 * A - 1 ≤ m := hlb ▸ hhi.1
      have h2 : m ≤ 2 * A ^ 3 - 1 := hcube4 ▸ hm_lo
      omega
    have hm_ub : 2 * m < (2 ^ n) ^ 3 / 2 := by
      rw [hcube2]; rw [hcube4] at hpair; omega
    exact h.abdonTorresCode_permutationAutEquiv_of_wesemeyer hk hPinj hP hPne hPsurj
      hpair.1 hm_ub
  · have hpair : ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 4 ≤ m ∧
        m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2 :=
      hm.resolve_left fun hlo ↦ hm_lo hlo.2
    have hM : dualParam n = 4 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 :=
      dualParam_eq_of_two_le h.two_le
    have hub : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2 =
        4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 3 := by
      rw [h2n, Nat.sub_sub, Nat.sub_sub]
      have h1 : 4 * (2 * A) + 6 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
        have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
        have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        omega
      have h2 : 4 * A + 3 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
      have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 6) =
          2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 3)) := by
        zify [h1, h2]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    have hm1 : 2 * A ^ 3 + 2 * A ^ 2 - 2 * A - 1 ≤ m := hlb ▸ hpair.1
    have hm2 : m ≤ 4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 3 := hub ▸ hpair.2
    have hm_le : m ≤ dualParam n := by rw [hM]; omega
    set m' := dualParam n - m
    have hm'1 : 2 ^ n + 1 ≤ m' := by
      dsimp only [m']; rw [hM, h2n]; omega
    have hm'_ub : 2 * m' < (2 ^ n) ^ 3 / 2 := by
      dsimp only [m']; rw [hM, hcube2]; omega
    have hdual_eq : TauCeti.permutationAut (h.abdonTorresCode hP hPne m) =
        TauCeti.permutationAut (h.abdonTorresCode hP hPne m') := by
      rw [h.abdonTorresCode_def, h.abdonTorresCode_def,
        show (m' : ℤ) = (dualParam n : ℤ) - (m : ℤ) from Nat.cast_sub hm_le]
      exact h.permutationAut_onePointCode_dual hk hPinj hP hPne hPsurj (m : ℤ)
    exact (MulEquiv.subgroupCongr hdual_eq).trans
      (h.abdonTorresCode_permutationAutEquiv_of_wesemeyer hk hPinj hP hPne hPsurj hm'1 hm'_ub)

end FiniteFieldCodeAut

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
