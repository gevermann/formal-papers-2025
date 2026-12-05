module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import TauCeti.Geometry.Toric.Algebraic.Regular

import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Root Monoids on Affine Toric Varieties

Formalization of Section 4 (Theorem 4.2 / Theorem 1.1, Remark 4.4, Proposition 4.5, and Lemma 4.6)
from Nistiuk and Zaitseva, *Root monoids and active algebraic groups* (`arXiv:2510.16638`), using
standard Lean axioms: the root monoid comultiplication and coalgebra laws, the monoid structure on
$X_\sigma(K)$ with neutral element $x_\tau$ and unit group $X_\tau(K) \cong \mathbb{G}_a^k \rtimes
T$, the commutativity criterion, and existence of root monoids with prescribed unit group.
-/

public section

open scoped TensorProduct
open TauCeti.Toric

namespace Papers.arxiv_2510_16638

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ}
variable {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}

private theorem finset_sum_hom_apply {α : Type*} (s : Finset α) (f : α → N →+ ℤ) (n : N) :
    (∑ a ∈ s, f a) n = ∑ a ∈ s, f a n :=
  map_sum (AddMonoidHom.eval n) f s

private theorem finset_sum_nsmul_add {α : Type*} (s : Finset α) (a b : α → ℕ)
    (f : α → N →+ ℤ) (n : N) :
    (∑ x ∈ s, (a x • f x) n) + ∑ x ∈ s, (b x • f x) n = ∑ x ∈ s, ((a x + b x) • f x) n := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [AddMonoidHom.smul_apply, nsmul_eq_mul]; push_cast; ring

private theorem dualSemigroup_pairing_nonneg (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    (u : dualSemigroup hi σ) (ρ : ToricRay τ) :
    0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
  rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
  exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _

private theorem pairing_toNat_add (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    (u v : dualSemigroup hi σ) (ρ : ToricRay τ) :
    ((u + v).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat =
      (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat +
        (v.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by
  have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
  have hv0 := dualSemigroup_pairing_nonneg hσ hτ v ρ
  change (u.1 _ + v.1 _).toNat = _; omega

private theorem rootIndexBox_eq_piFinset (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    [Fintype (ToricRay τ)] [DecidableEq (ToricRay τ)] (u : dualSemigroup hi σ) :
    rootIndexBox hi hσ hτ u =
      Fintype.piFinset fun ρ : ToricRay τ =>
        Finset.range ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat + 1) := by
  ext c; simp [mem_rootIndexBox_iff]

private theorem rootShiftSnd_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) (ρ : ToricRay τ) :
    (rootShiftSnd hcomp u c).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) =
      u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) - (c ρ : ℤ) := by
  classical
  rw [rootShiftSnd_coe hcomp hc, AddMonoidHom.add_apply, finset_sum_hom_apply,
    Finset.sum_eq_single ρ]
  · simp [hcomp.pairing_snd_self ρ, sub_eq_add_neg]
  · intro r _ hne; simp [hcomp.pairing_snd_ne r ρ (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ) h

private theorem rootShiftFstCompl_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) (ρ : ToricRay τ) :
    (rootShiftFstCompl hcomp u c).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = (c ρ : ℤ) := by
  classical
  rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply, finset_sum_hom_apply,
    Finset.sum_eq_single ρ]
  · have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
    have hle := mem_rootIndexBox_iff.mp hc ρ
    simp only [AddMonoidHom.smul_apply, nsmul_eq_mul, hcomp.pairing_fst_self ρ]; omega
  · intro r _ hne; simp [hcomp.pairing_fst_ne r ρ (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ) h

private theorem rootBinomCoeff_add_vandermonde [Fintype (ToricRay τ)]
    (u v : dualSemigroup hi σ) (c : ToricRay τ → ℕ) :
    rootBinomCoeff hi hσ hτ (u + v) c =
      ∑ p ∈ (rootIndexBox hi hσ hτ u ×ˢ rootIndexBox hi hσ hτ v).filter
          (fun p => p.1 + p.2 = c),
        rootBinomCoeff hi hσ hτ u p.1 * rootBinomCoeff hi hσ hτ v p.2 := by
  classical
  let du : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  let dv : ToricRay τ → ℕ := fun ρ => (v.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  let S : ToricRay τ → Finset (ℕ × ℕ) := fun ρ =>
    (Finset.range (du ρ + 1) ×ˢ Finset.range (dv ρ + 1)).filter (fun q => q.1 + q.2 = c ρ)
  have h1d : ∀ ρ : ToricRay τ,
      Nat.choose ((u + v).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat (c ρ) =
        ∑ q ∈ S ρ, Nat.choose (du ρ) q.1 * Nat.choose (dv ρ) q.2 := fun ρ => by
    rw [pairing_toNat_add hσ hτ u v ρ, Nat.add_choose_eq]; symm
    refine Finset.sum_subset_zero_on_sdiff (fun q hq =>
      Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hq).2) (fun q hq => ?_) (fun _ _ => rfl)
    simp only [S, Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hq
    push Not at hq
    have hgt : du ρ < q.1 ∨ dv ρ < q.2 := by
      by_contra hle; push Not at hle; exact hq.2 ⟨by omega, by omega⟩ hq.1
    exact hgt.elim (fun h1 => mul_eq_zero.mpr (Or.inl (Nat.choose_eq_zero_of_lt h1)))
      (fun h2 => mul_eq_zero.mpr (Or.inr (Nat.choose_eq_zero_of_lt h2)))
  rw [rootBinomCoeff_def]; simp_rw [h1d]; rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun f _ => (fun ρ => (f ρ).1, fun ρ => (f ρ).2)) ?_ ?_ ?_
    (fun _ _ => by simp only [rootBinomCoeff_def, ← Finset.prod_mul_distrib]; rfl)
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_filter, Finset.mem_product, mem_rootIndexBox_iff, mem_rootIndexBox_iff]
    refine ⟨⟨fun ρ => ?_, fun ρ => ?_⟩, funext fun ρ => (Finset.mem_filter.mp (hf ρ)).2⟩ <;>
      · have hρ := hf ρ
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hρ
        dsimp only [du, dv] at hρ ⊢; omega
  · intro f₁ _ f₂ _ h; simp only [Prod.mk.injEq] at h
    exact funext fun ρ => Prod.ext (congrFun h.1 ρ) (congrFun h.2 ρ)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, mem_rootIndexBox_iff, mem_rootIndexBox_iff] at hp
    refine ⟨fun ρ => (p.1 ρ, p.2 ρ), Fintype.mem_piFinset.mpr fun ρ => ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (hp.1.1 ρ), Nat.lt_succ_of_le (hp.1.2 ρ)⟩, congrFun hp.2 ρ⟩

/-- The root monoid comultiplication $\Delta : K[S_\sigma] \to K[S_\sigma] \otimes_K K[S_\sigma]$
as a $K$-algebra homomorphism, extending `rootComulLinear`. -/
noncomputable def rootComulAlgHom (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    ToricRing K hi σ →ₐ[K] ToricRing K hi σ ⊗[K] ToricRing K hi σ := by
  classical
  let g : dualSemigroup hi σ → ToricRing K hi σ ⊗[K] ToricRing K hi σ := fun u =>
    ∑ c ∈ rootIndexBox hi hσ hτ u, (rootBinomCoeff hi hσ hτ u c : K) •
      (charMonomial K (rootShiftSnd hcomp u c) ⊗ₜ[K] charMonomial K (rootShiftFstCompl hcomp u c))
  refine AddMonoidAlgebra.lift K (ToricRing K hi σ ⊗[K] ToricRing K hi σ) (dualSemigroup hi σ)
    { toFun := fun u => g (Multiplicative.toAdd u), map_one' := ?_, map_mul' := fun u v => ?_ }
  · change g 0 = 1; simp only [g]
    have h0 : (0 : ToricRay τ → ℕ) ∈ rootIndexBox hi hσ hτ 0 :=
      mem_rootIndexBox_iff.mpr fun _ => by simp
    rw [Finset.sum_eq_single (0 : ToricRay τ → ℕ)]
    · rw [rootBinomCoeff_def,
        show rootShiftSnd hcomp 0 0 = 0 from by ext n; simp [rootShiftSnd_coe hcomp h0],
        show rootShiftFstCompl hcomp 0 0 = 0 from by ext n; simp [rootShiftFstCompl_coe hcomp h0]]
      simp [Algebra.TensorProduct.one_def]
    · intro c hc hne; exfalso; apply hne; ext ρ; simpa using mem_rootIndexBox_iff.mp hc ρ
    · intro h; exact absurd h0 h
  · change g (Multiplicative.toAdd u + Multiplicative.toAdd v) =
      g (Multiplicative.toAdd u) * g (Multiplicative.toAdd v)
    set a := Multiplicative.toAdd u; set b := Multiplicative.toAdd v
    simp only [g]; rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      ← charMonomial_add]; rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ rootIndexBox hi hσ hτ a ×ˢ rootIndexBox hi hσ hτ b,
        p.1 + p.2 ∈ rootIndexBox hi hσ hτ (a + b) := fun p hp => by
      rw [Finset.mem_product, mem_rootIndexBox_iff, mem_rootIndexBox_iff] at hp
      exact mem_rootIndexBox_iff.mpr fun ρ =>
        (pairing_toNat_add hσ hτ a b ρ).symm ▸ Nat.add_le_add (hp.1 ρ) (hp.2 ρ)
    symm; rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hshifts : ∀ p ∈ (rootIndexBox hi hσ hτ a ×ˢ rootIndexBox hi hσ hτ b).filter
        (fun p => p.1 + p.2 = c),
        rootShiftSnd hcomp a p.1 + rootShiftSnd hcomp b p.2 = rootShiftSnd hcomp (a + b) c ∧
        rootShiftFstCompl hcomp a p.1 + rootShiftFstCompl hcomp b p.2 =
          rootShiftFstCompl hcomp (a + b) c := by
      intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp; refine ⟨?_, ?_⟩
      · ext n
        have h1 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hp.1.1)
        have h2 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hp.1.2)
        have h3 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hc)
        simp only [AddMonoidHom.add_apply, finset_sum_hom_apply] at h1 h2 h3
        have hab_n : (a + b).1 n = a.1 n + b.1 n := rfl
        have hsum : (∑ ρ, (p.1 ρ • e₂ ρ) n) + ∑ ρ, (p.2 ρ • e₂ ρ) n = ∑ ρ, (c ρ • e₂ ρ) n :=
          (finset_sum_nsmul_add _ _ _ _ _).trans <|
            Finset.sum_congr rfl fun ρ _ => by rw [← congrFun hp.2 ρ]; rfl
        change (rootShiftSnd hcomp a p.1).1 n + (rootShiftSnd hcomp b p.2).1 n =
          (rootShiftSnd hcomp (a + b) c).1 n; linarith
      · ext n
        have h1 := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hp.1.1)
        have h2 := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hp.1.2)
        have h3 := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hc)
        simp only [AddMonoidHom.add_apply, finset_sum_hom_apply] at h1 h2 h3
        have hab_n : (a + b).1 n = a.1 n + b.1 n := rfl
        have hsum :
            (∑ ρ, (((a.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - p.1 ρ) • e₁ ρ) n) +
            (∑ ρ, (((b.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - p.2 ρ) • e₁ ρ) n) =
            ∑ ρ, ((((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ) •
              e₁ ρ) n :=
          (finset_sum_nsmul_add _ _ _ _ _).trans <| Finset.sum_congr rfl fun ρ _ => by
            have h1' := mem_rootIndexBox_iff.mp hp.1.1 ρ
            have h2' := mem_rootIndexBox_iff.mp hp.1.2 ρ
            have hρ : p.1 ρ + p.2 ρ = c ρ := congrFun hp.2 ρ
            rw [show ((a.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - p.1 ρ) +
                ((b.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - p.2 ρ) =
                ((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ from by
              rw [pairing_toNat_add hσ hτ a b ρ]; omega]
        change (rootShiftFstCompl hcomp a p.1).1 n + (rootShiftFstCompl hcomp b p.2).1 n =
          (rootShiftFstCompl hcomp (a + b) c).1 n; linarith
    trans ∑ p ∈ (rootIndexBox hi hσ hτ a ×ˢ rootIndexBox hi hσ hτ b).filter
        (fun p => p.1 + p.2 = c),
        ((rootBinomCoeff hi hσ hτ a p.1 : K) * (rootBinomCoeff hi hσ hτ b p.2 : K)) •
          (charMonomial K (rootShiftSnd hcomp (a + b) c) ⊗ₜ[K]
            charMonomial K (rootShiftFstCompl hcomp (a + b) c))
    · exact Finset.sum_congr rfl fun p hp => by rw [(hshifts p hp).1, (hshifts p hp).2]
    · rw [← Finset.sum_smul]; congr 1; rw [rootBinomCoeff_add_vandermonde a b c]; push_cast; rfl

/-- Evaluation of `rootComulAlgHom` on a character monomial $\chi^u$. -/
@[simp]
theorem rootComulAlgHom_charMonomial {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (u : dualSemigroup hi σ) :
    rootComulAlgHom K hcomp (charMonomial K u) =
      ∑ c ∈ rootIndexBox hi hσ hτ u,
        (rootBinomCoeff hi hσ hτ u c : K) •
          (charMonomial K (rootShiftSnd hcomp u c) ⊗ₜ[K]
            charMonomial K (rootShiftFstCompl hcomp u c)) := by
  simp [rootComulAlgHom, charMonomial_def]

/-- The underlying linear map of `rootComulAlgHom` coincides with `rootComulLinear`. -/
theorem rootComulAlgHom_toLinearMap (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (rootComulAlgHom K hcomp).toLinearMap = rootComulLinear K hcomp := by
  ext u
  simpa [charMonomial_def] using
    (rootComulAlgHom_charMonomial (K := K) hcomp u).trans
      (rootComulLinear_charMonomial (K := K) hcomp u).symm

/-- Coassociativity of the root monoid comultiplication `rootComulAlgHom`. -/
theorem rootComulAlgHom_coassoc (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (Algebra.TensorProduct.assoc K K K (ToricRing K hi σ) (ToricRing K hi σ)
          (ToricRing K hi σ)).toAlgHom.comp
        ((Algebra.TensorProduct.map (rootComulAlgHom K hcomp)
          (AlgHom.id K (ToricRing K hi σ))).comp (rootComulAlgHom K hcomp)) =
      (Algebra.TensorProduct.map (AlgHom.id K (ToricRing K hi σ))
          (rootComulAlgHom K hcomp)).comp (rootComulAlgHom K hcomp) := by
  classical
  apply toricRing_algHom_ext; intro u
  simp only [AlgHom.comp_apply, rootComulAlgHom_charMonomial, map_sum, map_smul,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul', AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.assoc_tmul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨c, a⟩ hp
    simp only [Finset.mem_sigma, mem_rootIndexBox_iff] at hp ⊢
    have hca : ∀ ρ, (c + a) ρ ≤ (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by
      intro ρ; have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
      have h1 := hp.1 ρ; have h2 := hp.2 ρ
      rw [rootShiftSnd_pairing hcomp (mem_rootIndexBox_iff.mpr hp.1) ρ] at h2
      change c ρ + a ρ ≤ _; omega
    refine ⟨hca, fun ρ => ?_⟩
    rw [rootShiftFstCompl_pairing hcomp (mem_rootIndexBox_iff.mpr hca) ρ]
    change c ρ ≤ ((c ρ + a ρ : ℕ) : ℤ).toNat; omega
  · rintro ⟨c₁, a₁⟩ _ ⟨c₂, a₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨hsum, rfl⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun ρ => ?_))
    have hρ : c₁ ρ + a₁ ρ = c₁ ρ + a₂ ρ := congrFun hsum ρ; dsimp only; omega
  · rintro ⟨c', b⟩ hp
    simp only [Finset.mem_sigma, mem_rootIndexBox_iff] at hp
    have hb_le : ∀ ρ, b ρ ≤ c' ρ := fun ρ => by
      have h2 := hp.2 ρ
      rw [rootShiftFstCompl_pairing hcomp (mem_rootIndexBox_iff.mpr hp.1) ρ] at h2; omega
    refine ⟨⟨b, fun ρ => c' ρ - b ρ⟩, ?_, Sigma.ext (funext fun ρ => Nat.add_sub_of_le (hb_le ρ))
      (heq_of_eq rfl)⟩
    simp only [Finset.mem_sigma, mem_rootIndexBox_iff]
    refine ⟨fun ρ => le_trans (hb_le ρ) (hp.1 ρ), fun ρ => ?_⟩
    rw [rootShiftSnd_pairing hcomp
      (mem_rootIndexBox_iff.mpr fun r => le_trans (hb_le r) (hp.1 r)) ρ]
    have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
    have h1 := hp.1 ρ; have h2 := hb_le ρ; omega
  · rintro ⟨c, a⟩ hp
    simp only [Finset.mem_sigma] at hp; have hc := hp.1; have ha := hp.2
    have hca : c + a ∈ rootIndexBox hi hσ hτ u := mem_rootIndexBox_iff.mpr fun ρ => by
      have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
      have h1 := mem_rootIndexBox_iff.mp hc ρ; have h2 := mem_rootIndexBox_iff.mp ha ρ
      rw [rootShiftSnd_pairing hcomp hc ρ] at h2; change c ρ + a ρ ≤ _; omega
    have hcb : c ∈ rootIndexBox hi hσ hτ (rootShiftFstCompl hcomp u (c + a)) :=
      mem_rootIndexBox_iff.mpr fun ρ => by
        rw [rootShiftFstCompl_pairing hcomp hca ρ]; change c ρ ≤ ((c ρ + a ρ : ℕ) : ℤ).toNat; omega
    have hcoeff :
        rootBinomCoeff hi hσ hτ u c * rootBinomCoeff hi hσ hτ (rootShiftSnd hcomp u c) a =
          rootBinomCoeff hi hσ hτ u (c + a) *
            rootBinomCoeff hi hσ hτ (rootShiftFstCompl hcomp u (c + a)) c := by
      simp only [rootBinomCoeff_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ; have h1 := mem_rootIndexBox_iff.mp hc ρ
      rw [rootShiftSnd_pairing hcomp hc ρ, rootShiftFstCompl_pairing hcomp hca ρ]
      set d := (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
      rw [show (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) - (c ρ : ℤ)).toNat = d - c ρ
            from by omega,
          show ((c + a) ρ : ℤ).toNat = c ρ + a ρ from by
            change ((c ρ + a ρ : ℕ) : ℤ).toNat = _; omega]
      simpa [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n := d) (k := c ρ + a ρ) (s := c ρ) (Nat.le_add_right _ _)).symm
    have hs1 : rootShiftSnd hcomp (rootShiftSnd hcomp u c) a = rootShiftSnd hcomp u (c + a) := by
      ext n
      have h1 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp ha)
      have h2 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hc)
      have h3 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hca)
      simp only [AddMonoidHom.add_apply, finset_sum_hom_apply] at h1 h2 h3
      have hsum : (∑ ρ, (c ρ • e₂ ρ) n) + ∑ ρ, (a ρ • e₂ ρ) n = ∑ ρ, ((c + a) ρ • e₂ ρ) n :=
        finset_sum_nsmul_add Finset.univ c a e₂ n
      linarith
    have hs2 : rootShiftFstCompl hcomp (rootShiftSnd hcomp u c) a =
        rootShiftSnd hcomp (rootShiftFstCompl hcomp u (c + a)) c := by
      ext n
      have h1 := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp ha)
      have h2 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hc)
      have h3 := congrArg (fun f : N →+ ℤ => f n) (rootShiftSnd_coe hcomp hcb)
      have h4 := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hca)
      simp only [AddMonoidHom.add_apply, finset_sum_hom_apply] at h1 h2 h3 h4
      have hsum :
          ∑ ρ, ((((rootShiftSnd hcomp u c).1
              (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - a ρ) • e₁ ρ) n =
          ∑ ρ, (((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - (c + a) ρ) •
              e₁ ρ) n := Finset.sum_congr rfl fun ρ _ => by
        rw [rootShiftSnd_pairing hcomp hc ρ]
        have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ; have h1' := mem_rootIndexBox_iff.mp hc ρ
        rw [show (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) - (c ρ : ℤ)).toNat - a ρ =
          (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - (c + a) ρ from by
          change _ = _ - (c ρ + a ρ); omega]
      linarith
    have hs3 : rootShiftFstCompl hcomp u c =
        rootShiftFstCompl hcomp (rootShiftFstCompl hcomp u (c + a)) c := by
      ext n
      have hc_n := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hc)
      have hcb_n := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hcb)
      have hca_n := congrArg (fun f : N →+ ℤ => f n) (rootShiftFstCompl_coe hcomp hca)
      simp only [AddMonoidHom.add_apply, finset_sum_hom_apply] at hc_n hcb_n hca_n
      have hsum :
          (∑ ρ, (((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - (c + a) ρ) •
              e₁ ρ) n) +
          (∑ ρ, ((((rootShiftFstCompl hcomp u (c + a)).1
              (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ) • e₁ ρ) n) =
          ∑ ρ, (((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ) • e₁ ρ) n :=
        (finset_sum_nsmul_add _ _ _ _ _).trans <| Finset.sum_congr rfl fun ρ _ => by
          rw [rootShiftFstCompl_pairing hcomp hca ρ]
          have h1' : c ρ + a ρ ≤ (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat :=
            mem_rootIndexBox_iff.mp hca ρ
          rw [show ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - (c + a) ρ) +
              (((c + a) ρ : ℤ).toNat - c ρ) =
              (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ from by
            change (_ - (c ρ + a ρ)) + (((c ρ + a ρ : ℕ) : ℤ).toNat - c ρ) = _; omega]
      linarith
    have hcast :
        ((rootBinomCoeff hi hσ hτ u c : K) *
          (rootBinomCoeff hi hσ hτ (rootShiftSnd hcomp u c) a : K)) =
        ((rootBinomCoeff hi hσ hτ u (c + a) : K) *
          (rootBinomCoeff hi hσ hτ (rootShiftFstCompl hcomp u (c + a)) c : K)) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hcoeff]
    dsimp only; rw [hs1, hs2, hs3, hcast]
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]

/-- Left counitality of `rootComulAlgHom` with respect to `rootCounit`. -/
theorem rootComul_counit_left (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (Algebra.TensorProduct.lid K (ToricRing K hi σ)).toAlgHom.comp
        ((Algebra.TensorProduct.map (rootCounit K hτ)
          (AlgHom.id K (ToricRing K hi σ))).comp (rootComulAlgHom K hcomp)) =
      AlgHom.id K (ToricRing K hi σ) := by
  classical
  apply toricRing_algHom_ext; intro u
  simp only [AlgHom.comp_apply, rootComulAlgHom_charMonomial, map_sum, map_smul,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.lid_tmul, rootCounit_def]
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  have hd : d ∈ rootIndexBox hi hσ hτ u := mem_rootIndexBox_iff.mpr fun _ => le_rfl
  rw [Finset.sum_eq_single d]
  · have hperp : rootShiftSnd hcomp u d ∈ dualSemigroupPerp hi σ τ :=
      (mem_dualSemigroupPerp_iff_forall_ray hσ hτ _).mpr fun ρ => by
        rw [rootShiftSnd_pairing hcomp hd ρ]
        have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ; simp only [d]; omega
    rw [distinguishedPoint_charMonomial_of_mem hτ.le hperp,
      show rootShiftFstCompl hcomp u d = u from by
        ext n; rw [rootShiftFstCompl_coe hcomp hd]; simp [d], rootBinomCoeff_def]; simp [d]
  · intro c hc hne
    have hnot : rootShiftSnd hcomp u c ∉ dualSemigroupPerp hi σ τ := fun h => hne <| funext fun ρ =>
      by
        have hρ := (mem_dualSemigroupPerp_iff_forall_ray hσ hτ _).mp h ρ
        rw [rootShiftSnd_pairing hcomp hc ρ] at hρ
        have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ; simp only [d]; omega
    rw [distinguishedPoint_charMonomial_of_notMem hτ.le hnot, zero_smul, smul_zero]
  · intro h; exact absurd hd h

/-- Right counitality of `rootComulAlgHom` with respect to `rootCounit`. -/
theorem rootComul_counit_right (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (Algebra.TensorProduct.rid K K (ToricRing K hi σ)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id K (ToricRing K hi σ))
          (rootCounit K hτ)).comp (rootComulAlgHom K hcomp)) =
      AlgHom.id K (ToricRing K hi σ) := by
  classical
  apply toricRing_algHom_ext; intro u
  simp only [AlgHom.comp_apply, rootComulAlgHom_charMonomial, map_sum, map_smul,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.rid_tmul, rootCounit_def]
  have h0 : (0 : ToricRay τ → ℕ) ∈ rootIndexBox hi hσ hτ u :=
    mem_rootIndexBox_iff.mpr fun _ => Nat.zero_le _
  rw [Finset.sum_eq_single (0 : ToricRay τ → ℕ)]
  · have hperp : rootShiftFstCompl hcomp u 0 ∈ dualSemigroupPerp hi σ τ :=
      (mem_dualSemigroupPerp_iff_forall_ray hσ hτ _).mpr fun ρ => by
        rw [rootShiftFstCompl_pairing hcomp h0 ρ]; simp
    rw [distinguishedPoint_charMonomial_of_mem hτ.le hperp,
      show rootShiftSnd hcomp u 0 = u from by ext n; rw [rootShiftSnd_coe hcomp h0]; simp,
      rootBinomCoeff_def]; simp
  · intro c hc hne
    have hnot : rootShiftFstCompl hcomp u c ∉ dualSemigroupPerp hi σ τ := fun h => hne <|
      funext fun ρ => by
        have hρ := (mem_dualSemigroupPerp_iff_forall_ray hσ hτ _).mp h ρ
        rw [rootShiftFstCompl_pairing hcomp hc ρ] at hρ; exact_mod_cast hρ
    rw [distinguishedPoint_charMonomial_of_notMem hτ.le hnot, zero_smul, smul_zero]
  · intro h; exact absurd h0 h

/-- Pointwise root monoid multiplication $x * y$ on $K$-points of $X_\sigma$ induced by the
comultiplication `rootComulAlgHom`. -/
noncomputable def rootMul {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x y : ToricPoint K hi σ) : ToricPoint K hi σ :=
  (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)).comp (rootComulAlgHom K hcomp)

/-- Definitional unfolding of `rootMul`. -/
theorem rootMul_def {K : Type*} [CommRing K] (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (x y : ToricPoint K hi σ) :
    rootMul hcomp x y =
      (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)).comp
        (rootComulAlgHom K hcomp) := by rfl

/-- Evaluation of `rootMul` on a character monomial $\chi^u$ yields `rootMulVal`. -/
@[simp]
theorem rootMul_charMonomial {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x y : ToricPoint K hi σ) (u : dualSemigroup hi σ) :
    rootMul hcomp x y (charMonomial K u) = rootMulVal hcomp x y u := by
  simp only [rootMul_def, AlgHom.comp_apply, rootComulAlgHom_charMonomial, map_sum, map_smul,
    Algebra.TensorProduct.lift_tmul, smul_eq_mul, rootMulVal_def, mul_assoc]

private theorem rootMul_charMonomial_of_perp {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x y : ToricPoint K hi σ) {u : dualSemigroup hi σ} (hu : u ∈ dualSemigroupPerp hi σ τ) :
    rootMul hcomp x y (charMonomial K u) = x (charMonomial K u) * y (charMonomial K u) := by
  rw [rootMul_charMonomial, rootMulVal_def]
  have h0 := (mem_dualSemigroupPerp_iff_forall_ray hσ hτ u).mp hu
  have h0_mem : (0 : ToricRay τ → ℕ) ∈ rootIndexBox hi hσ hτ u :=
    mem_rootIndexBox_iff.mpr fun ρ => by simp [h0 ρ]
  rw [Finset.sum_eq_single (0 : ToricRay τ → ℕ)]
  · rw [rootBinomCoeff_def,
      show rootShiftSnd hcomp u 0 = u from by ext n; rw [rootShiftSnd_coe hcomp h0_mem]; simp,
      show rootShiftFstCompl hcomp u 0 = u from by
        ext n; rw [rootShiftFstCompl_coe hcomp h0_mem]; simp [h0]]; simp
  · intro c hc hne; exfalso; apply hne; ext ρ
    have hle := mem_rootIndexBox_iff.mp hc ρ
    simp only [h0 ρ, Int.toNat_zero, Nat.le_zero] at hle; exact hle
  · intro h; exact absurd h0_mem h

/-- Associativity of the root monoid multiplication `rootMul`. -/
theorem rootMul_assoc {K : Type*} [CommRing K] (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (x y z : ToricPoint K hi σ) :
    rootMul hcomp (rootMul hcomp x y) z = rootMul hcomp x (rootMul hcomp y z) := by
  let Lxy := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)
  let Lyz := Algebra.TensorProduct.lift y z (fun _ _ => Commute.all _ _)
  let L₁ := Algebra.TensorProduct.lift Lxy z (fun _ _ => Commute.all _ _)
  let L₂ := Algebra.TensorProduct.lift x Lyz (fun _ _ => Commute.all _ _)
  have hL : L₁ = L₂.comp (Algebra.TensorProduct.assoc K K K (ToricRing K hi σ)
      (ToricRing K hi σ) (ToricRing K hi σ)).toAlgHom := by
    refine Algebra.TensorProduct.ext' fun ab c => ?_
    induction ab using TensorProduct.inductionOn with
    | tmul a b => simp [L₁, L₂, Lxy, Lyz, mul_assoc]
    | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
  have hleft : rootMul hcomp (rootMul hcomp x y) z =
      L₁.comp ((Algebra.TensorProduct.map (rootComulAlgHom K hcomp)
        (AlgHom.id K (ToricRing K hi σ))).comp (rootComulAlgHom K hcomp)) := by
    rw [rootMul_def, ← AlgHom.comp_assoc]; congr 1
    exact Algebra.TensorProduct.ext' fun _ _ => by simp [rootMul_def, L₁, Lxy]
  have hright : rootMul hcomp x (rootMul hcomp y z) =
      L₂.comp ((Algebra.TensorProduct.map (AlgHom.id K (ToricRing K hi σ))
        (rootComulAlgHom K hcomp)).comp (rootComulAlgHom K hcomp)) := by
    rw [rootMul_def, ← AlgHom.comp_assoc]; congr 1
    exact Algebra.TensorProduct.ext' fun _ _ => by simp [rootMul_def, L₂, Lyz]
  rw [hleft, hright, hL, AlgHom.comp_assoc, rootComulAlgHom_coassoc]

/-- Left identity of `rootMul` at the distinguished point $x_\tau$. -/
@[simp]
theorem rootMul_one_left {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) :
    rootMul hcomp (distinguishedPoint K hi σ τ hτ.le) x = x := by
  have hfac : Algebra.TensorProduct.lift (distinguishedPoint K hi σ τ hτ.le) x
      (fun _ _ => Commute.all _ _) =
      x.comp ((Algebra.TensorProduct.lid K (ToricRing K hi σ)).toAlgHom.comp
        (Algebra.TensorProduct.map (rootCounit K hτ) (AlgHom.id K (ToricRing K hi σ)))) :=
    Algebra.TensorProduct.ext' fun _ _ => by simp [rootCounit_def, smul_eq_mul]
  rw [rootMul_def, hfac, AlgHom.comp_assoc, AlgHom.comp_assoc, rootComul_counit_left,
    AlgHom.comp_id]

/-- Right identity of `rootMul` at the distinguished point $x_\tau$. -/
@[simp]
theorem rootMul_one_right {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) :
    rootMul hcomp x (distinguishedPoint K hi σ τ hτ.le) = x := by
  have hfac : Algebra.TensorProduct.lift x (distinguishedPoint K hi σ τ hτ.le)
      (fun _ _ => Commute.all _ _) =
      x.comp ((Algebra.TensorProduct.rid K K (ToricRing K hi σ)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K (ToricRing K hi σ)) (rootCounit K hτ))) :=
    Algebra.TensorProduct.ext' fun _ _ => by simp [rootCounit_def, smul_eq_mul, mul_comm]
  rw [rootMul_def, hfac, AlgHom.comp_assoc, AlgHom.comp_assoc, rootComul_counit_right,
    AlgHom.comp_id]

/-- The affine toric variety $X_\sigma(K)$ equipped with its root monoid multiplication
determined by a compatible root family `hcomp`. -/
@[ext]
structure RootMonoidPoint (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] where
  /-- The underlying $K$-point of $X_\sigma$. -/
  toPoint : ToricPoint K hi σ

noncomputable instance instMonoidRootMonoidPoint {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    Monoid (RootMonoidPoint K hcomp) where
  mul x y := ⟨rootMul hcomp x.toPoint y.toPoint⟩
  one := ⟨distinguishedPoint K hi σ τ hτ.le⟩
  mul_assoc x y z := by ext1; exact rootMul_assoc hcomp x.toPoint y.toPoint z.toPoint
  one_mul x := by ext1; exact rootMul_one_left hcomp x.toPoint
  mul_one x := by ext1; exact rootMul_one_right hcomp x.toPoint

@[simp]
theorem RootMonoidPoint.mul_toPoint {K : Type*} [CommRing K]
    {hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂} [Fintype (ToricRay τ)]
    (x y : RootMonoidPoint K hcomp) :
    (x * y).toPoint = rootMul hcomp x.toPoint y.toPoint := by rfl

@[simp]
theorem RootMonoidPoint.one_toPoint {K : Type*} [CommRing K]
    {hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂} [Fintype (ToricRay τ)] :
    (1 : RootMonoidPoint K hcomp).toPoint = distinguishedPoint K hi σ τ hτ.le := by rfl

private theorem faceEmbedding_refl (ρ : ToricRay τ) :
    ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ = ρ :=
  ToricRay.toPointedCone_injective
    (ToricRay.toPointedCone_faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)

/-- Restricting a compatible root family for $\tau \preceq \sigma$ to the face cone $\tau$ itself
yields a compatible root family for $\tau \preceq \tau$. -/
theorem IsCompatibleRootFamily.restrictToFace
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) :
    IsCompatibleRootFamily hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) e₁ e₂ where
  isDemazureRoot_fst ρ := by
    rw [faceEmbedding_refl, isDemazureRoot_iff]
    exact ⟨hcomp.pairing_fst_self ρ, fun ρ' hne => by rw [hcomp.pairing_fst_ne ρ ρ' hne]⟩
  isDemazureRoot_snd ρ := by
    rw [faceEmbedding_refl, isDemazureRoot_iff]
    exact ⟨hcomp.pairing_snd_self ρ, fun ρ' hne => by rw [hcomp.pairing_snd_ne ρ ρ' hne]⟩
  pairing_fst_ne := hcomp.pairing_fst_ne
  pairing_snd_ne := hcomp.pairing_snd_ne

/-- Root monoid multiplication restricted to $K$-points of the open face chart $X_\tau$. -/
noncomputable def rootMulFace {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x y : ToricPoint K hi τ) : ToricPoint K hi τ :=
  rootMul hcomp.restrictToFace x y

/-- Definitional unfolding of `rootMulFace`. -/
theorem rootMulFace_def {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x y : ToricPoint K hi τ) :
    rootMulFace hcomp x y = rootMul hcomp.restrictToFace x y := by rfl

/-- Restricting the distinguished point of $X_\tau$ along $\tau \le \sigma$ yields the
distinguished point $x_\tau \in X_\sigma$. -/
theorem restrictToricPoint_distinguishedPoint {K : Type*} [CommRing K] (hτle : τ ≤ σ) :
    restrictToricPoint hτle (distinguishedPoint K hi τ τ le_rfl) =
      distinguishedPoint K hi σ τ hτle := by
  apply toricPoint_ext; intro u; rw [restrictToricPoint_charMonomial]
  have hiff : (⟨u.1, dualSemigroup_anti hi hτle u.2⟩ : dualSemigroup hi τ) ∈
      dualSemigroupPerp hi τ τ ↔ u ∈ dualSemigroupPerp hi σ τ := by
    simp [mem_dualSemigroupPerp_iff]
  by_cases hu : u ∈ dualSemigroupPerp hi σ τ
  · rw [distinguishedPoint_charMonomial_of_mem hτle hu,
      distinguishedPoint_charMonomial_of_mem le_rfl (hiff.mpr hu)]
  · rw [distinguishedPoint_charMonomial_of_notMem hτle hu,
      distinguishedPoint_charMonomial_of_notMem le_rfl (mt hiff.mp hu)]

/-- Restriction from $X_\tau$ to $X_\sigma$ is compatible with the root monoid multiplication. -/
theorem restrictToricPoint_rootMulFace {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x y : ToricPoint K hi τ) :
    restrictToricPoint hτ.le (rootMulFace hcomp x y) =
      rootMul hcomp (restrictToricPoint hτ.le x) (restrictToricPoint hτ.le y) := by
  apply toricPoint_ext; intro u
  rw [restrictToricPoint_charMonomial, rootMulFace_def, rootMul_charMonomial, rootMul_charMonomial,
    rootMulVal_def, rootMulVal_def]
  let u' : dualSemigroup hi τ := ⟨u.1, dualSemigroup_anti hi hτ.le u.2⟩
  have hbox : rootIndexBox hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u' =
      rootIndexBox hi hσ hτ u := by ext c; simp [mem_rootIndexBox_iff, u']
  rw [hbox]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := hbox.symm ▸ hc
  rw [show rootBinomCoeff hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u' c =
        rootBinomCoeff hi hσ hτ u c from by simp only [rootBinomCoeff_def, u'],
    show rootShiftSnd hcomp.restrictToFace u' c =
        ⟨(rootShiftSnd hcomp u c).1, dualSemigroup_anti hi hτ.le (rootShiftSnd hcomp u c).2⟩ from
      by ext n; rw [rootShiftSnd_coe hcomp.restrictToFace hc', rootShiftSnd_coe hcomp hc],
    show rootShiftFstCompl hcomp.restrictToFace u' c =
        ⟨(rootShiftFstCompl hcomp u c).1,
          dualSemigroup_anti hi hτ.le (rootShiftFstCompl hcomp u c).2⟩ from
      by ext n; rw [rootShiftFstCompl_coe hcomp.restrictToFace hc', rootShiftFstCompl_coe hcomp hc],
    restrictToricPoint_charMonomial, restrictToricPoint_charMonomial]

/-- The dual semigroup involution $u \mapsto -u - \sum_\rho \langle p_\rho, u \rangle
(e_1^{(\rho)} + e_2^{(\rho)})$ on $S_\tau$ governing inversion on the open face chart $X_\tau$. -/
noncomputable def rootFaceInvShift (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi τ) : dualSemigroup hi τ :=
  ⟨-u.1 - ∑ ρ : ToricRay τ,
      (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₁ ρ + e₂ ρ), by
    classical
    rw [mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ)]; intro ρ'
    rw [AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, finset_sum_hom_apply,
      Finset.sum_eq_single ρ']
    · simp only [AddMonoidHom.smul_apply, AddMonoidHom.add_apply, nsmul_eq_mul,
        hcomp.pairing_fst_self ρ', hcomp.pairing_snd_self ρ']
      have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) u.1).mp u.2 ρ'
      omega
    · intro ρ _ hne
      simp [hcomp.pairing_fst_ne ρ ρ' (Ne.symm hne), hcomp.pairing_snd_ne ρ ρ' (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ ρ') h⟩

theorem rootFaceInvShift_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi τ) :
    (rootFaceInvShift hcomp u : N →+ ℤ) =
      -u.1 - ∑ ρ : ToricRay τ,
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₁ ρ + e₂ ρ) := by rfl

/-- Explicit two-sided inverse on the face chart $X_\tau$ for the root monoid multiplication,
sending $\chi^u$ to $(-1)^{\sum_\rho \langle p_\rho, u \rangle}
\chi^{\mathrm{rootFaceInvShift}(u)}(y)$. -/
noncomputable def rootFaceInv {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y : ToricPoint K hi τ) : ToricPoint K hi τ :=
  toricPointEquiv K hi τ
    { toFun := fun u =>
        ((-1 : K) ^ ∑ ρ : ToricRay τ,
          ((Multiplicative.toAdd u).1
            (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
          y (charMonomial K (rootFaceInvShift hcomp (Multiplicative.toAdd u)))
      map_one' := by
        have h0 : rootFaceInvShift hcomp 0 = 0 := by ext n; simp [rootFaceInvShift_coe]
        change ((-1 : K) ^ ∑ ρ : ToricRay τ, (0 : ℤ).toNat) *
            y (charMonomial K (rootFaceInvShift hcomp 0)) = 1
        rw [h0]; simp
      map_mul' := fun u v => by
        set a := Multiplicative.toAdd u; set b := Multiplicative.toAdd v
        have hdeg := pairing_toNat_add (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) a b
        have hshift_add : rootFaceInvShift hcomp (a + b) =
            rootFaceInvShift hcomp a + rootFaceInvShift hcomp b := by
          ext n
          have h1 := congrArg (fun f : N →+ ℤ => f n) (rootFaceInvShift_coe hcomp (a + b))
          have h2 := congrArg (fun f : N →+ ℤ => f n) (rootFaceInvShift_coe hcomp a)
          have h3 := congrArg (fun f : N →+ ℤ => f n) (rootFaceInvShift_coe hcomp b)
          simp only [AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, finset_sum_hom_apply]
            at h1 h2 h3
          have hab_n : (a + b).1 n = a.1 n + b.1 n := rfl
          have hsum :
              (∑ ρ, ((a.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
                  (e₁ ρ + e₂ ρ)) n) +
              (∑ ρ, ((b.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
                  (e₁ ρ + e₂ ρ)) n) =
              ∑ ρ, (((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
                (e₁ ρ + e₂ ρ)) n :=
            (finset_sum_nsmul_add _ _ _ _ _).trans
              (Finset.sum_congr rfl fun ρ _ => by rw [hdeg ρ])
          change (rootFaceInvShift hcomp (a + b)).1 n =
            (rootFaceInvShift hcomp a).1 n + (rootFaceInvShift hcomp b).1 n
          linarith
        change ((-1 : K) ^ ∑ ρ : ToricRay τ,
            ((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
            y (charMonomial K (rootFaceInvShift hcomp (a + b))) = _
        simp_rw [hdeg, Finset.sum_add_distrib, pow_add, hshift_add, charMonomial_add, map_mul]
        ring }

/-- Evaluation of `rootFaceInv` on a character monomial $\chi^u$. -/
@[simp]
theorem rootFaceInv_charMonomial {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y : ToricPoint K hi τ) (u : dualSemigroup hi τ) :
    rootFaceInv hcomp y (charMonomial K u) =
      ((-1 : K) ^ ∑ ρ : ToricRay τ,
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
        y (charMonomial K (rootFaceInvShift hcomp u)) := by
  simp [rootFaceInv]

/-- Left inverse identity on $X_\tau$: `(rootFaceInv hcomp y) * y = x_τ`. -/
theorem rootMulFace_inv_left {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y : ToricPoint K hi τ) :
    rootMulFace hcomp (rootFaceInv hcomp y) y = distinguishedPoint K hi τ τ le_rfl := by
  classical
  apply toricPoint_ext; intro u
  rw [rootMulFace_def, rootMul_charMonomial, rootMulVal_def]
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  let w : dualSemigroup hi τ :=
    ⟨-∑ ρ : ToricRay τ, d ρ • e₂ ρ, by
      rw [mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ)]; intro ρ'
      rw [AddMonoidHom.neg_apply, finset_sum_hom_apply, Finset.sum_eq_single ρ']
      · simp [hcomp.pairing_snd_self ρ']
      · intro ρ _ hne; simp [hcomp.pairing_snd_ne ρ ρ' (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ ρ') h⟩
  have hterm : ∀ c ∈ rootIndexBox hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u,
      (rootBinomCoeff hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u c : K) *
        rootFaceInv hcomp y (charMonomial K (rootShiftSnd hcomp.restrictToFace u c)) *
        y (charMonomial K (rootShiftFstCompl hcomp.restrictToFace u c)) =
      (∏ ρ : ToricRay τ, (Nat.choose (d ρ) (c ρ) : K) * (-1 : K) ^ (d ρ - c ρ)) *
        y (charMonomial K w) := by
    intro c hc
    rw [rootFaceInv_charMonomial, mul_assoc, mul_assoc, ← map_mul, ← charMonomial_add]
    have hdeg : ∀ ρ : ToricRay τ,
        ((rootShiftSnd hcomp.restrictToFace u c).1
          (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat = d ρ - c ρ := fun ρ => by
      have hp := rootShiftSnd_pairing hcomp.restrictToFace hc ρ
      have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) u.1).mp u.2 ρ
      have hle := mem_rootIndexBox_iff.mp hc ρ; simp only [d] at hle ⊢; omega
    have hw : rootFaceInvShift hcomp (rootShiftSnd hcomp.restrictToFace u c) +
        rootShiftFstCompl hcomp.restrictToFace u c = w := by
      ext n
      rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply, rootFaceInvShift_coe,
        AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, finset_sum_hom_apply]
      have hsum :
          ∑ ρ : ToricRay τ,
              (((rootShiftSnd hcomp.restrictToFace u c).1
                (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₁ ρ + e₂ ρ)) n =
          (∑ ρ, ((d ρ - c ρ) • e₁ ρ) n) + ∑ ρ, ((d ρ - c ρ) • e₂ ρ) n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by
          rw [hdeg ρ]; simp only [AddMonoidHom.smul_apply, AddMonoidHom.add_apply, nsmul_eq_mul]
          ring
      have hsum2 : (∑ ρ, (c ρ • e₂ ρ) n) + ∑ ρ, ((d ρ - c ρ) • e₂ ρ) n =
          ∑ ρ, (d ρ • e₂ ρ) n :=
        (finset_sum_nsmul_add _ _ _ _ _).trans
          (Finset.sum_congr rfl fun ρ _ => by rw [Nat.add_sub_of_le (mem_rootIndexBox_iff.mp hc ρ)])
      rw [hsum, rootShiftSnd_coe hcomp.restrictToFace hc,
        rootShiftFstCompl_coe hcomp.restrictToFace hc]
      dsimp only [w, d]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, finset_sum_hom_apply]
      linarith
    rw [hw, ← mul_assoc]; congr 1
    simp_rw [rootBinomCoeff_def, hdeg]
    rw [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    rootIndexBox_eq_piFinset (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u,
    ← Finset.prod_univ_sum (f := fun ρ k => (Nat.choose (d ρ) k : K) * (-1 : K) ^ (d ρ - k))]
  have hprod :
      (∏ ρ : ToricRay τ, ∑ k ∈ Finset.range (d ρ + 1),
          (Nat.choose (d ρ) k : K) * (-1 : K) ^ (d ρ - k)) =
      ∏ ρ : ToricRay τ, (0 : K) ^ (d ρ) := Finset.prod_congr rfl fun ρ _ => by
    have hbin := add_pow (1 : K) (-1 : K) (d ρ)
    simp only [add_neg_cancel, one_pow, one_mul] at hbin
    rw [hbin]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hprod]
  by_cases hu : u ∈ dualSemigroupPerp hi τ τ
  · rw [distinguishedPoint_charMonomial_of_mem le_rfl hu]
    have hd0 : ∀ ρ : ToricRay τ, d ρ = 0 := fun ρ => by
      simp [d, (mem_dualSemigroupPerp_iff_forall_ray (hσ.of_isFaceOf hτ)
        (PointedCone.IsFaceOf.refl τ) u).mp hu ρ]
    rw [show w = 0 from by ext n; simp [w, hd0]]; simp [hd0]
  · rw [distinguishedPoint_charMonomial_of_notMem le_rfl hu]
    have hex : ∃ ρ : ToricRay τ, d ρ ≠ 0 := by
      by_contra hall; push Not at hall; apply hu
      rw [mem_dualSemigroupPerp_iff_forall_ray (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ)]
      intro ρ
      have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) u.1).mp u.2 ρ
      have h0 := hall ρ; simp only [d] at h0; omega
    rcases hex with ⟨ρ₀, hρ₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ ρ₀) (zero_pow hρ₀), zero_mul]

/-- The open face chart $X_\tau(K)$ equipped with its root monoid group structure. -/
@[ext]
structure RootFaceGroup (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] where
  /-- The underlying $K$-point of $X_\tau$. -/
  toPoint : ToricPoint K hi τ

noncomputable instance instGroupRootFaceGroup {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    Group (RootFaceGroup K hcomp) where
  mul x y := ⟨rootMulFace hcomp x.toPoint y.toPoint⟩
  one := ⟨distinguishedPoint K hi τ τ le_rfl⟩
  inv x := ⟨rootFaceInv hcomp x.toPoint⟩
  mul_assoc x y z := by ext1; exact rootMul_assoc hcomp.restrictToFace x.toPoint y.toPoint z.toPoint
  one_mul x := by ext1; exact rootMul_one_left hcomp.restrictToFace x.toPoint
  mul_one x := by ext1; exact rootMul_one_right hcomp.restrictToFace x.toPoint
  inv_mul_cancel x := by ext1; exact rootMulFace_inv_left hcomp x.toPoint

/-- Right inverse identity on $X_\tau$: `y * (rootFaceInv hcomp y) = x_τ`. -/
theorem rootMulFace_inv_right {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y : ToricPoint K hi τ) :
    rootMulFace hcomp y (rootFaceInv hcomp y) = distinguishedPoint K hi τ τ le_rfl :=
  congrArg RootFaceGroup.toPoint (mul_inv_cancel (⟨y⟩ : RootFaceGroup K hcomp))

/-- The difference character $e_2^{(\rho)} - e_1^{(\rho)} \in \tau^\perp \cap M$ attached to each
ray $\rho \in \mathrm{Ray}(\tau)$ of a compatible root family. -/
noncomputable def rootCharDiff (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) : dualSemigroupPerp hi τ τ := by
  have hzero : ∀ ρ' : ToricRay τ,
      (e₂ ρ - e₁ ρ) (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := fun ρ' => by
    rw [AddMonoidHom.sub_apply]
    by_cases h : ρ' = ρ
    · subst h; rw [hcomp.pairing_snd_self, hcomp.pairing_fst_self]; simp
    · rw [hcomp.pairing_snd_ne ρ ρ' h, hcomp.pairing_fst_ne ρ ρ' h]; simp
  refine ⟨⟨e₂ ρ - e₁ ρ, (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) _).mpr
    fun ρ' => by rw [hzero ρ']⟩, ?_⟩
  exact (mem_dualSemigroupPerp_iff_forall_ray (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ)
    _).mpr hzero

@[simp]
theorem rootCharDiff_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (ρ : ToricRay τ) :
    ((rootCharDiff hcomp ρ : dualSemigroup hi τ) : N →+ ℤ) = e₂ ρ - e₁ ρ := by rfl

/-- Diagonal torus action $\psi : T \to \mathrm{Aut}(\mathbb{G}_a^{\mathrm{Ray}(\tau)})$
determined by a family of characters $\chi : \mathrm{Ray}(\tau) \to M(\tau)$. -/
def rootTorusAction (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (τ : PointedCone ℝ V) (χ : ToricRay τ → dualSemigroupPerp hi τ τ) :
    (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ) →*
      MulAut (Multiplicative (ToricRay τ → K)) where
  toFun t :=
    { toFun := fun α => Multiplicative.ofAdd fun ρ =>
        (t (Multiplicative.ofAdd (χ ρ)) : K) * Multiplicative.toAdd α ρ
      invFun := fun α => Multiplicative.ofAdd fun ρ =>
        (((t (Multiplicative.ofAdd (χ ρ)))⁻¹ : Kˣ) : K) * Multiplicative.toAdd α ρ
      left_inv := fun α => Multiplicative.toAdd.injective (funext fun ρ => by simp [← mul_assoc])
      right_inv := fun α => Multiplicative.toAdd.injective (funext fun ρ => by simp [← mul_assoc])
      map_mul' := fun α₁ α₂ => Multiplicative.toAdd.injective (funext fun ρ => by simp [mul_add]) }
  map_one' := MulEquiv.ext fun α => Multiplicative.toAdd.injective (funext fun ρ => by simp)
  map_mul' t₁ t₂ :=
    MulEquiv.ext fun α => Multiplicative.toAdd.injective (funext fun ρ => by simp [mul_assoc])

@[simp]
theorem rootTorusAction_apply {K : Type*} [CommRing K]
    (χ : ToricRay τ → dualSemigroupPerp hi τ τ)
    (t : Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)
    (α : Multiplicative (ToricRay τ → K)) (ρ : ToricRay τ) :
    Multiplicative.toAdd (rootTorusAction K hi τ χ t α) ρ =
      (t (Multiplicative.ofAdd (χ ρ)) : K) * Multiplicative.toAdd α ρ := by rfl

private noncomputable def rootFaceCoord (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) : dualSemigroup hi τ :=
  ⟨-e₁ ρ, (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) _).mpr fun ρ' => by
    rw [AddMonoidHom.neg_apply]
    by_cases h : ρ' = ρ
    · subst h; rw [hcomp.pairing_fst_self]; simp
    · rw [hcomp.pairing_fst_ne ρ ρ' h]; simp⟩

private theorem rootFaceCoord_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ r : ToricRay τ) [Decidable (r = ρ)] :
    ((rootFaceCoord hcomp ρ).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat =
      if r = ρ then 1 else 0 := by
  change (-e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat = _
  split_ifs with h
  · subst h; rw [hcomp.pairing_fst_self]; simp
  · rw [hcomp.pairing_fst_ne ρ r h]; simp

private noncomputable def rootFacePerpPart (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi τ) : dualSemigroupPerp hi τ τ := by
  have hmem : u.1 + ∑ ρ : ToricRay τ,
      (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ ∈ dualSemigroup hi τ :=
    add_sum_mem_dualSemigroup_fst hcomp.restrictToFace fun ρ => by
      have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) u.1).mp u.2 ρ
      omega
  refine ⟨⟨_, hmem⟩, (mem_dualSemigroupPerp_iff_forall_ray (hσ.of_isFaceOf hτ)
    (PointedCone.IsFaceOf.refl τ) _).mpr fun ρ' => ?_⟩
  classical
  change (u.1 + ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
      e₁ ρ) (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0
  rw [AddMonoidHom.add_apply, finset_sum_hom_apply, Finset.sum_eq_single ρ']
  · simp only [AddMonoidHom.smul_apply, nsmul_eq_mul, hcomp.pairing_fst_self ρ']
    have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) u.1).mp u.2 ρ'
    omega
  · intro ρ _ hne; simp [hcomp.pairing_fst_ne ρ ρ' (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ') h

private noncomputable def toricPointToFaceTorus {K : Type*} [CommRing K]
    (x : ToricPoint K hi τ) : Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ where
  toFun u :=
    let w := (Multiplicative.toAdd u : dualSemigroupPerp hi τ τ)
    let wneg : dualSemigroup hi τ := ⟨-w.1.1, (mem_dualSemigroup hi (-w.1.1)).mpr fun y hy => by
      rw [map_neg, LinearMap.neg_apply, mem_dualSemigroupPerp_iff.mp w.2 y hy, neg_zero]⟩
    { val := x (charMonomial K w.1), inv := x (charMonomial K wneg)
      val_inv := by rw [← map_mul, ← charMonomial_add,
        show w.1 + wneg = 0 from by ext n; simp [wneg], charMonomial_zero, map_one]
      inv_val := by rw [← map_mul, ← charMonomial_add,
        show wneg + w.1 = 0 from by ext n; simp [wneg], charMonomial_zero, map_one] }
  map_one' := by ext; simp
  map_mul' u v := Units.ext <| by
    change x (charMonomial K ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1)) =
      x (charMonomial K (Multiplicative.toAdd u).1) * x (charMonomial K (Multiplicative.toAdd v).1)
    rw [charMonomial_add, map_mul]

private noncomputable def rootFaceGroupInvFun (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (g : Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
      (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)) : RootFaceGroup K hcomp :=
  ⟨toricPointEquiv K hi τ
    { toFun := fun u =>
        (g.right (Multiplicative.ofAdd (rootFacePerpPart hcomp (Multiplicative.toAdd u))) : K) *
          ∏ ρ : ToricRay τ, (Multiplicative.toAdd g.left ρ) ^
            ((Multiplicative.toAdd u).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
      map_one' := by
        have hp0 : rootFacePerpPart hcomp (0 : dualSemigroup hi τ) = 0 := by
          ext n; simp [rootFacePerpPart]
        change (g.right (Multiplicative.ofAdd (rootFacePerpPart hcomp 0)) : K) *
          ∏ ρ : ToricRay τ, (Multiplicative.toAdd g.left ρ) ^ (0 : ℤ).toNat = 1
        rw [hp0]; simp
      map_mul' := fun u v => by
        set a := Multiplicative.toAdd u; set b := Multiplicative.toAdd v
        have hdeg := pairing_toNat_add (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) a b
        have hp_add : rootFacePerpPart hcomp (a + b) =
            rootFacePerpPart hcomp a + rootFacePerpPart hcomp b := by
          ext n
          change (a + b).1 n + (∑ ρ, ((a + b).1
              (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n =
            (a.1 n + (∑ ρ, (a.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n) +
            (b.1 n + (∑ ρ, (b.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n)
          rw [finset_sum_hom_apply, finset_sum_hom_apply, finset_sum_hom_apply]
          have hsum :
              (∑ ρ, ((a.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n) +
              (∑ ρ, ((b.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n) =
              ∑ ρ, (((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n :=
            (finset_sum_nsmul_add _ _ _ _ _).trans (Finset.sum_congr rfl fun ρ _ => by rw [hdeg ρ])
          change a.1 n + b.1 n + _ = _; linarith
        have hprod :
            (∏ ρ, (Multiplicative.toAdd g.left ρ) ^
              ((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) =
            (∏ ρ, (Multiplicative.toAdd g.left ρ) ^
              (a.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
            (∏ ρ, (Multiplicative.toAdd g.left ρ) ^
              (b.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun ρ _ => by rw [hdeg ρ, pow_add]
        change (g.right (Multiplicative.ofAdd (rootFacePerpPart hcomp (a + b))) : K) *
            (∏ ρ, (Multiplicative.toAdd g.left ρ) ^
              ((a + b).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) = _
        rw [hp_add, ofAdd_add, map_mul, Units.val_mul, hprod]; ring }⟩

private theorem rootFaceGroupInvFun_charMonomial (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (g : Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
      (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)) (u : dualSemigroup hi τ) :
    (rootFaceGroupInvFun K hcomp g).toPoint (charMonomial K u) =
      (g.right (Multiplicative.ofAdd (rootFacePerpPart hcomp u)) : K) *
        ∏ ρ : ToricRay τ, (Multiplicative.toAdd g.left ρ) ^
          (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by
  simp [rootFaceGroupInvFun]

/-- Group isomorphism $X_\tau(K) \cong \mathbb{G}_a^{\mathrm{Ray}(\tau)} \rtimes_{\overline{\chi}}
T$ identifying the root group on $X_\tau$ with the semidirect product for
$\chi_\rho = e_2^{(\rho)} - e_1^{(\rho)}$. -/
noncomputable def rootFaceGroup_mulEquiv (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    RootFaceGroup K hcomp ≃*
      Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
        (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ) where
  toFun x := ⟨Multiplicative.ofAdd fun ρ => x.toPoint (charMonomial K (rootFaceCoord hcomp ρ)),
    toricPointToFaceTorus x.toPoint⟩
  invFun := rootFaceGroupInvFun K hcomp
  left_inv x := by
    ext1; apply toricPoint_ext; intro u; rw [rootFaceGroupInvFun_charMonomial]
    simp only [toricPointToFaceTorus, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mk]
    have hdecomp : u = (rootFacePerpPart hcomp u).1 + ∑ ρ : ToricRay τ,
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • rootFaceCoord hcomp ρ := by
      ext n
      rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply,
        show (∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
            rootFaceCoord hcomp ρ).1 = ∑ ρ : ToricRay τ,
            ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
              rootFaceCoord hcomp ρ).1 from map_sum (AddSubmonoid.subtype _) _ _]
      change u.1 n = (u.1 n + (∑ ρ, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
          e₁ ρ) n) + (∑ ρ, ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
          rootFaceCoord hcomp ρ).1) n
      rw [finset_sum_hom_apply, finset_sum_hom_apply]
      have hsum : ∑ ρ, ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat •
            rootFaceCoord hcomp ρ).1 n =
          -(∑ ρ, ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ) n) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by
          change ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (-e₁ ρ)) n = _; simp
      linarith
    conv_rhs => rw [hdecomp]
    rw [charMonomial_add, map_mul]; congr 1
    have hsum_mon : ∀ s : Finset (ToricRay τ), x.toPoint (charMonomial K (∑ ρ ∈ s,
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • rootFaceCoord hcomp ρ)) =
        ∏ ρ ∈ s, x.toPoint (charMonomial K (rootFaceCoord hcomp ρ)) ^
          (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ρ s hρ ih =>
        rw [Finset.sum_insert hρ, Finset.prod_insert hρ, charMonomial_add, map_mul,
          charMonomial_nsmul, map_pow, ih]
    exact (hsum_mon Finset.univ).symm
  right_inv g := by
    classical
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective; ext ρ
      change (rootFaceGroupInvFun K hcomp g).toPoint (charMonomial K (rootFaceCoord hcomp ρ)) = _
      rw [rootFaceGroupInvFun_charMonomial]
      have hp0 : rootFacePerpPart hcomp (rootFaceCoord hcomp ρ) = 0 := by
        ext n
        change (-e₁ ρ + ∑ r, ((rootFaceCoord hcomp ρ).1
            (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat • e₁ r) n = 0
        rw [AddMonoidHom.add_apply, finset_sum_hom_apply, Finset.sum_eq_single ρ]
        · rw [rootFaceCoord_pairing]; simp
        · intro r _ hne; rw [rootFaceCoord_pairing]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      rw [hp0, ofAdd_zero, map_one, Units.val_one, one_mul, Finset.prod_eq_single ρ]
      · rw [rootFaceCoord_pairing]; simp
      · intro r _ hne; rw [rootFaceCoord_pairing]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ ρ) h
    · refine MonoidHom.ext fun u => Units.ext ?_
      change (rootFaceGroupInvFun K hcomp g).toPoint (charMonomial K (Multiplicative.toAdd u).1) =
        (g.right u : K)
      rw [rootFaceGroupInvFun_charMonomial]
      have h0 : ∀ r : ToricRay τ,
          (Multiplicative.toAdd u).1.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) r) = 0 :=
        (mem_dualSemigroupPerp_iff_forall_ray (hσ.of_isFaceOf hτ)
          (PointedCone.IsFaceOf.refl τ) (Multiplicative.toAdd u).1).mp (Multiplicative.toAdd u).2
      have hpu : rootFacePerpPart hcomp (Multiplicative.toAdd u).1 = Multiplicative.toAdd u := by
        ext n; simp [rootFacePerpPart, h0]
      rw [hpu, ofAdd_toAdd]; simp [h0]
  map_mul' x y := by
    classical
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective; ext ρ
      change rootMulFace hcomp x.toPoint y.toPoint (charMonomial K (rootFaceCoord hcomp ρ)) =
        x.toPoint (charMonomial K (rootFaceCoord hcomp ρ)) +
          (toricPointToFaceTorus x.toPoint (Multiplicative.ofAdd (rootCharDiff hcomp ρ)) : K) *
            y.toPoint (charMonomial K (rootFaceCoord hcomp ρ))
      rw [rootMulFace_def, rootMul_charMonomial, rootMulVal_def]
      let u := rootFaceCoord hcomp ρ; let c₁ : ToricRay τ → ℕ := fun r => if r = ρ then 1 else 0
      have hbox : rootIndexBox hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u = {0, c₁} :=
        Finset.ext fun c => by
          simp only [mem_rootIndexBox_iff, Finset.mem_insert, Finset.mem_singleton, u,
            rootFaceCoord_pairing]
          refine ⟨fun hc => ?_, by rintro (rfl | rfl) r; exacts [Nat.zero_le _, by simp [c₁]]⟩
          by_cases hρ : c ρ = 0
          · left; ext r; by_cases hr : r = ρ
            · subst hr; exact hρ
            · simpa [hr] using hc r
          · right; ext r; by_cases hr : r = ρ
            · subst hr; have := hc r; simp only [↓reduceIte, c₁] at this ⊢; omega
            · simpa [hr, c₁] using hc r
      have hne : (0 : ToricRay τ → ℕ) ≠ c₁ := fun h => by have := congrFun h ρ; simp [c₁] at this
      rw [hbox, Finset.sum_pair hne]
      have h0_mem := hbox ▸ Finset.mem_insert_self (0 : ToricRay τ → ℕ) {c₁}
      have hc1_mem := hbox ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)
      have hs02 : rootShiftFstCompl hcomp.restrictToFace u 0 = 0 := by
        ext n; rw [rootShiftFstCompl_coe hcomp.restrictToFace h0_mem]
        simp only [Pi.zero_apply, tsub_zero, AddMonoidHom.add_apply, finset_sum_hom_apply]
        rw [Finset.sum_eq_single ρ]
        · rw [rootFaceCoord_pairing]; simp [u, rootFaceCoord]
        · intro r _ hr; rw [rootFaceCoord_pairing]; simp [hr]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      have hs11 : rootShiftSnd hcomp.restrictToFace u c₁ = (rootCharDiff hcomp ρ).1 := by
        ext n; rw [rootShiftSnd_coe hcomp.restrictToFace hc1_mem]
        simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]
        rw [Finset.sum_eq_single ρ]
        · simp [u, rootFaceCoord, c₁, sub_eq_neg_add]
        · intro r _ hr; simp [c₁, hr]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      have hs12 : rootShiftFstCompl hcomp.restrictToFace u c₁ = u := by
        ext n; rw [rootShiftFstCompl_coe hcomp.restrictToFace hc1_mem]
        simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]
        have hz : ∀ r, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat - c₁ r = 0 :=
          fun r => by simp [u, rootFaceCoord_pairing, c₁]
        simp [hz]
      rw [show rootBinomCoeff hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u 0 = 1 from by
            rw [rootBinomCoeff_def]; simp,
        show rootBinomCoeff hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) u c₁ = 1 from by
            rw [rootBinomCoeff_def]; simp [u, rootFaceCoord_pairing, c₁],
        show rootShiftSnd hcomp.restrictToFace u 0 = u from by
            ext n; rw [rootShiftSnd_coe hcomp.restrictToFace h0_mem]; simp,
        hs02, hs11, hs12]; simp [toricPointToFaceTorus, u]
    · ext u; exact rootMul_charMonomial_of_perp hcomp.restrictToFace x.toPoint y.toPoint
        (Multiplicative.toAdd u).2

/-- Restriction of $K$-points from $X_\tau$ to $X_\sigma$ is injective over a field $K$. -/
theorem restrictToricPoint_injective {K : Type*} [Field K] (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) : Function.Injective (restrictToricPoint (K := K) (hi := hi) hτ.le) := by
  obtain ⟨m, hm_mem, hm_ker⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hτ
  intro y₁ y₂ hEq; apply toricPoint_ext; intro u
  obtain ⟨n, hn⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm_mem (by rw [hm_ker]; exact u.2)
  let m_σ : dualSemigroup hi σ := ⟨m, hm_mem⟩
  let m_τ : dualSemigroup hi τ := ⟨m, dualSemigroup_anti hi hτ.le hm_mem⟩
  have hm_ne : y₁ (charMonomial K m_τ) ≠ 0 := by
    simpa [restrictToricPoint_charMonomial, m_σ, m_τ] using mem_faceOpenSubset_iff.mp
      (restrictToricPoint_mem_faceOpenSubset hτ.le y₁) m_σ
      (mem_dualSemigroupPerp_iff.mpr fun y hy => (hm_ker ▸ hy).2)
  have hm_eq : y₁ (charMonomial K m_τ) = y₂ (charMonomial K m_τ) := by
    simpa [restrictToricPoint_charMonomial, m_σ, m_τ] using
      congrArg (fun f => f (charMonomial K m_σ)) hEq
  have hprod_eq : y₁ (charMonomial K u) * y₁ (charMonomial K m_τ) ^ n =
      y₂ (charMonomial K u) * y₂ (charMonomial K m_τ) ^ n := by
    let un_σ : dualSemigroup hi σ := ⟨u.1 + n • m, hn⟩
    have hadd : (⟨un_σ.1, dualSemigroup_anti hi hτ.le un_σ.2⟩ : dualSemigroup hi τ) =
        u + n • m_τ := by ext k; simp [un_σ, m_τ]
    simpa only [restrictToricPoint_charMonomial, hadd, charMonomial_add, charMonomial_nsmul,
      map_mul, map_pow] using congrArg (fun f => f (charMonomial K un_σ)) hEq
  rw [← hm_eq] at hprod_eq; exact mul_right_cancel₀ (pow_ne_zero n hm_ne) hprod_eq

/-- Every $K$-point in the open subset $X_\tau \subseteq X_\sigma(K)$ over a field $K$ extends
to a $K$-point of $X_\tau$. -/
theorem exists_restrictToricPoint_eq_of_mem_faceOpenSubset {K : Type*} [Field K]
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) {x : ToricPoint K hi σ}
    (hx : x ∈ faceOpenSubset K hi σ τ) :
    ∃ y : ToricPoint K hi τ, restrictToricPoint hτ.le y = x := by
  classical
  obtain ⟨m, hm_mem, hm_ker⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hτ
  let m_σ : dualSemigroup hi σ := ⟨m, hm_mem⟩
  have hxm : x (charMonomial K m_σ) ≠ 0 := mem_faceOpenSubset_iff.mp hx m_σ
    (mem_dualSemigroupPerp_iff.mpr fun y hy => (hm_ker ▸ hy).2)
  have hex : ∀ u : dualSemigroup hi τ, ∃ n : ℕ, u.1 + n • m ∈ dualSemigroup hi σ := fun u =>
    exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm_mem (by rw [hm_ker]; exact u.2)
  have hval_indep : ∀ (u : dualSemigroup hi τ) (n₁ n₂ : ℕ)
      (h₁ : u.1 + n₁ • m ∈ dualSemigroup hi σ) (h₂ : u.1 + n₂ • m ∈ dualSemigroup hi σ),
      x (charMonomial K ⟨u.1 + n₁ • m, h₁⟩) * (x (charMonomial K m_σ))⁻¹ ^ n₁ =
      x (charMonomial K ⟨u.1 + n₂ • m, h₂⟩) * (x (charMonomial K m_σ))⁻¹ ^ n₂ := by
    intro u n₁ n₂ h₁ h₂
    have heq : (⟨u.1 + n₁ • m, h₁⟩ : dualSemigroup hi σ) + n₂ • m_σ =
        ⟨u.1 + n₂ • m, h₂⟩ + n₁ • m_σ := by ext k; simp [m_σ]; ring
    have hx_eq : x (charMonomial K ⟨u.1 + n₁ • m, h₁⟩) * x (charMonomial K m_σ) ^ n₂ =
        x (charMonomial K ⟨u.1 + n₂ • m, h₂⟩) * x (charMonomial K m_σ) ^ n₁ := by
      simpa [charMonomial_add, charMonomial_nsmul, map_mul, map_pow] using
        congrArg (fun w => x (charMonomial K w)) heq
    rw [inv_pow, inv_pow]; field_simp [pow_ne_zero n₁ hxm, pow_ne_zero n₂ hxm]
    rw [mul_comm (x (charMonomial K m_σ) ^ n₁)]; exact hx_eq
  let y : ToricPoint K hi τ := toricPointEquiv K hi τ
    { toFun := fun u =>
        x (charMonomial K ⟨(Multiplicative.toAdd u).1 + (hex (Multiplicative.toAdd u)).choose • m,
          (hex (Multiplicative.toAdd u)).choose_spec⟩) *
          (x (charMonomial K m_σ))⁻¹ ^ (hex (Multiplicative.toAdd u)).choose
      map_one' := by
        have h0 : (0 : dualSemigroup hi τ).1 + 0 • m ∈ dualSemigroup hi σ := by simp
        change x (charMonomial K ⟨(0 : dualSemigroup hi τ).1 + (hex 0).choose • m,
            (hex 0).choose_spec⟩) * (x (charMonomial K m_σ))⁻¹ ^ (hex 0).choose = 1
        rw [hval_indep 0 (hex 0).choose 0 (hex 0).choose_spec h0,
          show (⟨(0 : dualSemigroup hi τ).1 + 0 • m, h0⟩ : dualSemigroup hi σ) = 0 from by
            ext k; simp]; simp
      map_mul' := fun u v => by
        set a := Multiplicative.toAdd u; set b := Multiplicative.toAdd v
        have hsum : (a + b).1 + ((hex a).choose + (hex b).choose) • m ∈ dualSemigroup hi σ := by
          convert add_mem (hex a).choose_spec (hex b).choose_spec using 1
          ext k; simp [add_nsmul]; ring
        change x (charMonomial K ⟨(a + b).1 + (hex (a + b)).choose • m,
            (hex (a + b)).choose_spec⟩) *
            (x (charMonomial K m_σ))⁻¹ ^ (hex (a + b)).choose = _
        rw [hval_indep (a + b) (hex (a + b)).choose ((hex a).choose + (hex b).choose)
          (hex (a + b)).choose_spec hsum,
          show (⟨(a + b).1 + ((hex a).choose + (hex b).choose) • m, hsum⟩ : dualSemigroup hi σ) =
            ⟨a.1 + (hex a).choose • m, (hex a).choose_spec⟩ +
              ⟨b.1 + (hex b).choose • m, (hex b).choose_spec⟩ from by ext k; simp [add_nsmul]; ring,
          charMonomial_add, map_mul, pow_add]; ring }
  refine ⟨y, toricPoint_ext fun u => ?_⟩
  let u' : dualSemigroup hi τ := ⟨u.1, dualSemigroup_anti hi hτ.le u.2⟩
  have h0 : u'.1 + 0 • m ∈ dualSemigroup hi σ := by simp [u']
  rw [restrictToricPoint_charMonomial, show y (charMonomial K u') =
      x (charMonomial K ⟨u'.1 + (hex u').choose • m, (hex u').choose_spec⟩) *
        (x (charMonomial K m_σ))⁻¹ ^ (hex u').choose from by simp [y],
    hval_indep u' (hex u').choose 0 (hex u').choose_spec h0,
    show (⟨u'.1 + 0 • m, h0⟩ : dualSemigroup hi σ) = u from by ext k; simp [u']]; simp

/-- A $K$-point $x$ over a field $K$ is invertible for `rootMul` iff $x \in X_\tau$. -/
theorem isInvertible_rootMul_iff_mem_faceOpenSubset {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) :
    (∃ y : ToricPoint K hi σ,
        rootMul hcomp x y = distinguishedPoint K hi σ τ hτ.le ∧
        rootMul hcomp y x = distinguishedPoint K hi σ τ hτ.le) ↔
      x ∈ faceOpenSubset K hi σ τ := by
  refine ⟨fun ⟨y, hxy, _⟩ => mem_faceOpenSubset_iff.mpr fun u hu hzero => ?_, fun hx => ?_⟩
  · have h1 := congrArg (fun f => f (charMonomial K u)) hxy
    rw [rootMul_charMonomial_of_perp hcomp x y hu,
      distinguishedPoint_charMonomial_of_mem hτ.le hu, hzero, zero_mul] at h1
    exact zero_ne_one h1
  · obtain ⟨xτ, rfl⟩ := exists_restrictToricPoint_eq_of_mem_faceOpenSubset hσ hτ hx
    refine ⟨restrictToricPoint hτ.le (rootFaceInv hcomp xτ), ?_, ?_⟩
    · rw [← restrictToricPoint_rootMulFace hcomp, rootMulFace_inv_right,
        restrictToricPoint_distinguishedPoint]
    · rw [← restrictToricPoint_rootMulFace hcomp, rootMulFace_inv_left,
        restrictToricPoint_distinguishedPoint]

/-- A point of `RootMonoidPoint K hcomp` over a field $K$ is a unit iff its underlying point
belongs to the open face chart $X_\tau$. -/
theorem isUnit_rootMonoidPoint_iff_mem_faceOpenSubset {K : Type*} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : RootMonoidPoint K hcomp) : IsUnit x ↔ x.toPoint ∈ faceOpenSubset K hi σ τ := by
  rw [← isInvertible_rootMul_iff_mem_faceOpenSubset hcomp x.toPoint]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ ⟨(u⁻¹ : (RootMonoidPoint K hcomp)ˣ).val.toPoint,
      congrArg RootMonoidPoint.toPoint u.val_inv, congrArg RootMonoidPoint.toPoint u.inv_val⟩,
    fun ⟨y, hxy, hyx⟩ => ⟨⟨x, ⟨y⟩, by ext1; exact hxy, by ext1; exact hyx⟩, rfl⟩⟩

/-- Group isomorphism identifying the unit group of a root monoid over a field $K$ with
$\mathbb{G}_a^{\mathrm{Ray}(\tau)} \rtimes_{\overline{\chi}} T$ for
$\chi_\rho = e_2^{(\rho)} - e_1^{(\rho)}$. -/
noncomputable def rootUnitGroup_mulEquiv (K : Type*) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (RootMonoidPoint K hcomp)ˣ ≃*
      Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
        (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ) :=
  let liftFace (u : (RootMonoidPoint K hcomp)ˣ) :=
    exists_restrictToricPoint_eq_of_mem_faceOpenSubset hσ hτ
      ((isUnit_rootMonoidPoint_iff_mem_faceOpenSubset hcomp u.val).mp u.isUnit)
  let eFace : (RootMonoidPoint K hcomp)ˣ ≃* RootFaceGroup K hcomp :=
    { toFun := fun u => ⟨(liftFace u).choose⟩
      invFun := fun y =>
        ⟨⟨restrictToricPoint hτ.le y.toPoint⟩,
          ⟨restrictToricPoint hτ.le (rootFaceInv hcomp y.toPoint)⟩,
          by ext1; change rootMul hcomp _ _ = distinguishedPoint K hi σ τ hτ.le
             rw [← restrictToricPoint_rootMulFace, rootMulFace_inv_right,
               restrictToricPoint_distinguishedPoint],
          by ext1; change rootMul hcomp _ _ = distinguishedPoint K hi σ τ hτ.le
             rw [← restrictToricPoint_rootMulFace, rootMulFace_inv_left,
               restrictToricPoint_distinguishedPoint]⟩
      left_inv := fun u => by ext1; ext1; exact (liftFace u).choose_spec
      right_inv := fun y => by
        ext1; exact restrictToricPoint_injective hσ hτ (liftFace _).choose_spec
      map_mul' := fun u v => by
        ext1; apply restrictToricPoint_injective hσ hτ
        change restrictToricPoint hτ.le _ = restrictToricPoint hτ.le (rootMulFace hcomp _ _)
        rw [(liftFace (u * v)).choose_spec, restrictToricPoint_rootMulFace,
          (liftFace u).choose_spec, (liftFace v).choose_spec]; rfl }
  eFace.trans (rootFaceGroup_mulEquiv K hcomp)

/-- Root monoid structure on an affine toric variety $X_\sigma$ attached to a compatible family
of Demazure roots: associative unital multiplication with identity $x_\tau$ and unit group
$X_\tau \cong \mathbb{G}_a^{\mathrm{Ray}(\tau)} \rtimes_{\overline{\chi}} T$. -/
theorem theorem_4_2_root_monoid (K : Type*) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (∀ x y z : ToricPoint K hi σ,
        rootMul hcomp (rootMul hcomp x y) z = rootMul hcomp x (rootMul hcomp y z)) ∧
      (∀ x : ToricPoint K hi σ,
        rootMul hcomp (distinguishedPoint K hi σ τ hτ.le) x = x ∧
        rootMul hcomp x (distinguishedPoint K hi σ τ hτ.le) = x) ∧
      (∀ x : ToricPoint K hi σ,
        (∃ y, rootMul hcomp x y = distinguishedPoint K hi σ τ hτ.le ∧
          rootMul hcomp y x = distinguishedPoint K hi σ τ hτ.le) ↔
          x ∈ faceOpenSubset K hi σ τ) ∧
      Nonempty ((RootMonoidPoint K hcomp)ˣ ≃*
        Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
          (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)) :=
  ⟨rootMul_assoc hcomp, fun x => ⟨rootMul_one_left hcomp x, rootMul_one_right hcomp x⟩,
   isInvertible_rootMul_iff_mem_faceOpenSubset hcomp, ⟨rootUnitGroup_mulEquiv K hcomp⟩⟩

private theorem rootComulAlgHom_cocommutative_of_eq (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (heq : ∀ ρ : ToricRay τ, e₁ ρ = e₂ ρ) :
    (Algebra.TensorProduct.comm K (ToricRing K hi σ) (ToricRing K hi σ)).toAlgHom.comp
      (rootComulAlgHom K hcomp) = rootComulAlgHom K hcomp := by
  classical
  apply toricRing_algHom_ext; intro u
  simp only [AlgHom.comp_apply, rootComulAlgHom_charMonomial, map_sum, map_smul,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.comm_tmul]
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  refine Finset.sum_bij (fun c _ => fun ρ => d ρ - c ρ)
    (fun _ _ => mem_rootIndexBox_iff.mpr fun _ => Nat.sub_le _ _)
    (fun c₁ hc₁ c₂ hc₂ h => funext fun ρ => by
      have h1 : c₁ ρ ≤ d ρ := mem_rootIndexBox_iff.mp hc₁ ρ
      have h2 : c₂ ρ ≤ d ρ := mem_rootIndexBox_iff.mp hc₂ ρ
      have hρ : d ρ - c₁ ρ = d ρ - c₂ ρ := congrFun h ρ; omega)
    (fun c hc => ⟨fun ρ => d ρ - c ρ, mem_rootIndexBox_iff.mpr fun _ => Nat.sub_le _ _,
      funext fun ρ => Nat.sub_sub_self (mem_rootIndexBox_iff.mp hc ρ)⟩) (fun c hc => ?_)
  have hc' : (fun ρ => d ρ - c ρ) ∈ rootIndexBox hi hσ hτ u :=
    mem_rootIndexBox_iff.mpr fun _ => Nat.sub_le _ _
  have hb : rootBinomCoeff hi hσ hτ u c = rootBinomCoeff hi hσ hτ u (fun ρ => d ρ - c ρ) := by
    simp only [rootBinomCoeff_def]
    exact Finset.prod_congr rfl fun ρ _ => (Nat.choose_symm (mem_rootIndexBox_iff.mp hc ρ)).symm
  have hs1 : rootShiftFstCompl hcomp u c = rootShiftSnd hcomp u (fun ρ => d ρ - c ρ) := by
    ext n; rw [rootShiftFstCompl_coe hcomp hc, rootShiftSnd_coe hcomp hc']
    simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]; congr 1
    exact Finset.sum_congr rfl fun ρ _ => by simp [d, heq ρ]
  have hs2 : rootShiftSnd hcomp u c = rootShiftFstCompl hcomp u (fun ρ => d ρ - c ρ) := by
    ext n; rw [rootShiftSnd_coe hcomp hc, rootShiftFstCompl_coe hcomp hc']
    simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]; congr 1
    exact Finset.sum_congr rfl fun ρ _ => by
      simp [d, Nat.sub_sub_self (mem_rootIndexBox_iff.mp hc ρ), heq ρ]
  rw [hb, hs1, hs2]

/-- If $e_1^{(\rho)} = e_2^{(\rho)}$ for all rays $\rho$ of $\tau$, then `rootMul` is
commutative over any commutative ring $K$. -/
theorem rootMul_comm_of_eq {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (heq : ∀ ρ : ToricRay τ, e₁ ρ = e₂ ρ) (x y : ToricPoint K hi σ) :
    rootMul hcomp x y = rootMul hcomp y x := by
  have hlift : Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _) =
      (Algebra.TensorProduct.lift y x (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.comm K (ToricRing K hi σ) (ToricRing K hi σ)).toAlgHom :=
    Algebra.TensorProduct.ext' fun _ _ => by simp [mul_comm]
  rw [rootMul_def, hlift, AlgHom.comp_assoc, rootComulAlgHom_cocommutative_of_eq K hcomp heq,
    ← rootMul_def]

private theorem zpow_two_eq_one_iff {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    (Units.mk0 (2 : K) two_ne_zero) ^ m = 1 ↔ m = 0 := by
  refine ⟨fun hm => ?_, by rintro rfl; simp⟩
  have hnat : ∀ n : ℕ, (Units.mk0 (2 : K) two_ne_zero) ^ (n : ℤ) = 1 → n = 0 := fun n hn => by
    have hval : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by
      simpa [zpow_natCast] using congrArg Units.val hn
    have h2 : 2 ^ n = 1 := Nat.cast_injective hval
    by_contra hne
    have hge : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne); omega
  rcases Int.natAbs_eq m with hpos | hneg
  · have := hnat m.natAbs (by rwa [← hpos]); omega
  · have hinv : (Units.mk0 (2 : K) two_ne_zero) ^ (m.natAbs : ℤ) = 1 := by
      have h : ((Units.mk0 (2 : K) two_ne_zero) ^ m)⁻¹ = 1 := by rw [hm, inv_one]
      rwa [← zpow_neg, hneg, neg_neg] at h
    have := hnat m.natAbs hinv; omega

/-- Commutativity criterion over a field of characteristic zero: `rootMul` is commutative if and
only if $e_1^{(\rho)} = e_2^{(\rho)}$ for every ray $\rho$ of $\tau$. -/
theorem rootMul_comm_iff {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (∀ x y : ToricPoint K hi σ, rootMul hcomp x y = rootMul hcomp y x) ↔
      ∀ ρ : ToricRay τ, e₁ ρ = e₂ ρ := by
  refine ⟨fun hcomm ρ => ?_, rootMul_comm_of_eq hcomp⟩
  ext n; let a : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let t : Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ :=
    { toFun := fun u => a ^ ((Multiplicative.toAdd u).1.1 n), map_one' := by simp
      map_mul' := fun u v => by
        change a ^ (((Multiplicative.toAdd u).1.1 + (Multiplicative.toAdd v).1.1) n) = _
        rw [AddMonoidHom.add_apply, zpow_add] }
  let e := rootFaceGroup_mulEquiv K hcomp
  let G := Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
    (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)
  let g₁ : G := ⟨Multiplicative.ofAdd (fun _ => (1 : K)), 1⟩; let g₂ : G := ⟨1, t⟩
  have hface_comm : e.symm g₁ * e.symm g₂ = e.symm g₂ * e.symm g₁ := by
    ext1; apply restrictToricPoint_injective hσ hτ
    change restrictToricPoint hτ.le (rootMulFace hcomp _ _) =
      restrictToricPoint hτ.le (rootMulFace hcomp _ _)
    rw [restrictToricPoint_rootMulFace, restrictToricPoint_rootMulFace]; exact hcomm _ _
  have hg_comm : g₁ * g₂ = g₂ * g₁ := by simpa [map_mul] using congrArg e hface_comm
  have hleft : (1 : K) = (t (Multiplicative.ofAdd (rootCharDiff hcomp ρ)) : K) := by
    have h := congrArg (fun g : G => Multiplicative.toAdd g.left ρ) hg_comm
    dsimp only [g₁, g₂] at h
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at h
    simpa [rootTorusAction_apply] using h
  have hdiff : ((rootCharDiff hcomp ρ).1.1 n) = 0 :=
    (zpow_two_eq_one_iff (K := K) _).mp (Units.ext hleft.symm)
  simp only [rootCharDiff_coe, AddMonoidHom.sub_apply, sub_eq_zero] at hdiff; exact hdiff.symm

/-- Cocommutativity criterion for `rootComulAlgHom` over a field of characteristic zero: the
comultiplication is cocommutative iff $e_1^{(\rho)} = e_2^{(\rho)}$ for all rays $\rho$ of
$\tau$. -/
theorem rootComulAlgHom_cocommutative_iff {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (Algebra.TensorProduct.comm K (ToricRing K hi σ) (ToricRing K hi σ)).toAlgHom.comp
        (rootComulAlgHom K hcomp) = rootComulAlgHom K hcomp ↔
      ∀ ρ : ToricRay τ, e₁ ρ = e₂ ρ := by
  refine ⟨fun hcocomm => ?_, rootComulAlgHom_cocommutative_of_eq K hcomp⟩
  rw [← rootMul_comm_iff (K := K) hcomp]; intro x y
  have hlift : Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _) =
      (Algebra.TensorProduct.lift y x (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.comm K (ToricRing K hi σ) (ToricRing K hi σ)).toAlgHom :=
    Algebra.TensorProduct.ext' fun _ _ => by simp [mul_comm]
  rw [rootMul_def, hlift, AlgHom.comp_assoc, hcocomm, ← rootMul_def]

/-- For any regular face $\tau \preceq \sigma$ and prescribed vectors $c_\rho \in \tau^\perp \cap
M$, there exists a compatible root family $\{e_1^{(\rho)}, e_2^{(\rho)}\}$ with
$e_1^{(\rho)} - e_2^{(\rho)} = c_\rho$ for every ray $\rho \in \mathrm{Ray}(\tau)$. -/
theorem lemma_4_6_exists_compatible_root_family (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    (hτreg : IsRegularCone i τ) (c : ToricRay τ → (N →+ ℤ))
    (hc : ∀ ρ ρ' : ToricRay τ, c ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0) :
    ∃ e₁ e₂ : ToricRay τ → (N →+ ℤ),
      IsCompatibleRootFamily hi hσ hτ e₁ e₂ ∧ ∀ ρ : ToricRay τ, e₁ ρ - e₂ ρ = c ρ := by
  classical
  obtain ⟨l, b, hb⟩ := hτreg.exists_basis_sum
  have hb_gen : ∀ ρ : ToricRay τ, b (Sum.inl ρ) = primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ :=
    fun ρ => (hb ρ).eq_primitiveGenerator hi (hσ.of_isFaceOf hτ)
  let u : ToricRay τ → (N →+ ℤ) := fun ρ => -((b.coord (Sum.inl ρ)).toAddMonoidHom)
  have hu_self : ∀ ρ : ToricRay τ, u ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = -1 :=
    fun ρ => by rw [← hb_gen ρ]; simp [u]
  have hu_ne : ∀ ρ ρ' : ToricRay τ, ρ' ≠ ρ →
      u ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := fun ρ ρ' hne => by
    rw [← hb_gen ρ']; simp [u, b.coord_apply, b.repr_self, hne]
  obtain ⟨v, hv_mem, hv_ker⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hτ
  have hv_tau : ∀ ρ' : ToricRay τ, v (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := fun ρ' =>
    by
      have hmem : i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') ∈
          σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter v)) :=
        hv_ker.symm ▸ ρ'.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hτ) ρ')
      have h0 : hi.realCharacter v (i (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')) = 0 := hmem.2
      rw [hi.realCharacter_apply] at h0; exact_mod_cast h0
  have hv_pos : ∀ q : ToricRay σ, q ∉ Set.range (ToricRay.faceEmbedding hτ) →
      1 ≤ v (primitiveGenerator hi hσ q) := fun q hq => by
    have hnonneg := (mem_dualSemigroup_iff_primitiveGenerator hi hσ v).mp hv_mem q
    by_contra hlt; have hv0 : v (primitiveGenerator hi hσ q) = 0 := by omega
    have hmem_tau : i (primitiveGenerator hi hσ q) ∈ τ := hv_ker ▸
      ⟨q.1.2.le (primitiveGenerator_mem hi hσ q),
        by simp [LinearMap.mem_ker, hi.realCharacter_apply, hv0]⟩
    have hq_sal : (q.toPointedCone : ConvexCone ℝ V).Salient :=
      fun x hx hx0 hneg => hσ.salient x (q.1.2.le hx) hx0 (q.1.2.le hneg)
    have hne0 : i (primitiveGenerator hi hσ q) ≠ 0 := fun h0 =>
      primitiveGenerator_ne_zero hi hσ q (hi.injective (by simpa using h0))
    have hq_le : q.toPointedCone ≤ τ := by
      rw [ToricRay.eq_hull_singleton q hq_sal (primitiveGenerator_mem hi hσ q) hne0,
        PointedCone.hull, Submodule.span_le]
      rintro _ rfl; exact hmem_tau
    exact hq ((ToricRay.range_faceEmbedding hτ).symm ▸ hq_le)
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let bound : ToricRay τ → ToricRay σ → ℕ := fun ρ q =>
    (-(u ρ (primitiveGenerator hi hσ q))).toNat +
      (-(u ρ (primitiveGenerator hi hσ q) + c ρ (primitiveGenerator hi hσ q))).toNat
  let M : ToricRay τ → ℕ := fun ρ => Finset.univ.sup (bound ρ)
  have hroot : ∀ (w : ToricRay τ → (N →+ ℤ)) (ρ : ToricRay τ),
      w ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = -1 →
      (∀ ρ', ρ' ≠ ρ → w ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0) →
      (∀ q, (-(w ρ (primitiveGenerator hi hσ q))).toNat ≤ M ρ) →
      IsDemazureRoot hi hσ (ToricRay.faceEmbedding hτ ρ) (w ρ + M ρ • v) := by
    intro w ρ hw_self hw_ne hwM; rw [isDemazureRoot_iff]
    refine ⟨by rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]; simp [hw_self, hv_tau ρ],
      fun q hq => ?_⟩
    by_cases hmem : q ∈ Set.range (ToricRay.faceEmbedding hτ)
    · rcases hmem with ⟨ρ', rfl⟩
      rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ']
      simp [hw_ne ρ' (fun h => hq (by rw [h])), hv_tau ρ']
    · have hv1 := hv_pos q hmem
      have hle : -(w ρ (primitiveGenerator hi hσ q)) ≤ (M ρ : ℤ) :=
        le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr (hwM q))
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]; nlinarith
  let e₂ : ToricRay τ → (N →+ ℤ) := fun ρ => u ρ + M ρ • v
  let e₁ : ToricRay τ → (N →+ ℤ) := fun ρ => (u ρ + c ρ) + M ρ • v
  refine ⟨e₁, e₂,
    { isDemazureRoot_fst := fun ρ => hroot (fun r => u r + c r) ρ
        (by simp [hu_self ρ, hc ρ ρ]) (fun ρ' hne => by simp [hu_ne ρ ρ' hne, hc ρ ρ'])
        (fun q => le_trans (Nat.le_add_left _ _)
          (Finset.le_sup (f := bound ρ) (Finset.mem_univ q)))
      isDemazureRoot_snd := fun ρ => hroot u ρ (hu_self ρ) (hu_ne ρ)
        (fun q => le_trans (Nat.le_add_right _ _)
          (Finset.le_sup (f := bound ρ) (Finset.mem_univ q)))
      pairing_fst_ne := fun ρ ρ' hne => by simp [e₁, hu_ne ρ ρ' hne, hc ρ ρ', hv_tau ρ']
      pairing_snd_ne := fun ρ ρ' hne => by simp [e₂, hu_ne ρ ρ' hne, hv_tau ρ'] },
    fun ρ => by ext n; simp only [e₁, e₂, AddMonoidHom.sub_apply, AddMonoidHom.add_apply]; ring⟩

/-- Existence of a root monoid with prescribed unit group: for any regular face $\tau \preceq
\sigma$ and family of characters $\chi : \mathrm{Ray}(\tau) \to M(\tau)$, there exists a
compatible root family whose root monoid has unit group
$\mathbb{G}_a^{\mathrm{Ray}(\tau)} \rtimes_{\overline{\chi}} T$. -/
theorem prop_4_5_exists_root_monoid (K : Type*) [Field K] (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) (hτreg : IsRegularCone i τ) [Fintype (ToricRay τ)]
    (χ : ToricRay τ → dualSemigroupPerp hi τ τ) :
    ∃ (e₁ e₂ : ToricRay τ → (N →+ ℤ)) (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂),
      rootCharDiff hcomp = χ ∧
      Nonempty ((RootMonoidPoint K hcomp)ˣ ≃*
        Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ χ]
          (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)) := by
  have hc : ∀ ρ ρ' : ToricRay τ,
      (-(χ ρ).1.1) (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := fun ρ ρ' => by
    simp [(mem_dualSemigroupPerp_iff_forall_ray (hσ.of_isFaceOf hτ)
      (PointedCone.IsFaceOf.refl τ) (χ ρ).1).mp (χ ρ).2 ρ']
  obtain ⟨e₁, e₂, hcomp, hdiff⟩ :=
    lemma_4_6_exists_compatible_root_family hσ hτ hτreg (fun ρ => -(χ ρ).1.1) hc
  have hchar : rootCharDiff hcomp = χ := by
    ext ρ n; have h := congrArg (fun f => f n) (hdiff ρ)
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.neg_apply] at h
    change (e₂ ρ - e₁ ρ) n = (χ ρ).1.1 n; rw [AddMonoidHom.sub_apply]; linarith
  exact ⟨e₁, e₂, hcomp, hchar, hchar ▸ ⟨rootUnitGroup_mulEquiv K hcomp⟩⟩

end Papers.arxiv_2510_16638
