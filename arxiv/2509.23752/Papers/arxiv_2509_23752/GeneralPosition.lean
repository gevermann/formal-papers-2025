module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Spectrality of Prime Size
   Tiles", arXiv:2509.23752v7, https://arxiv.org/abs/2509.23752v7. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23752.MainTheorem1

import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# General Linear Position, Simplex Tiles, and Theorem 2 (`ThmMain2`)

Formalization of Section 3 (`LmSimplex`, `CorBasis`, `ThmMain2`, and the collinear tightness
example) of `arXiv:2509.23752v7`:

Formalization notes: None.

- **General linear position (`InGeneralLinearPosition`)**: Equivalence
  `inGeneralLinearPosition_iff_affineIndependent` with rational `AffineIndependent ℚ`, single
  basepoint criterion `inGeneralLinearPosition_of_exists`, and automatic dimension lower bound
  `inGeneralLinearPosition_dim_le` ($p - 1 \le d$).
- **Lemma 6 (`lmSimplex`)**: The simplex set
  $A = \{0, (1,0,\ldots,0), (0,2,0,\ldots,0), \ldots, (0,\ldots,0,p-1)\} \subseteq
  \mathbb{Z}_p^{p-1}$ is both tiling and spectral in $\mathbb{Z}_p^{p-1}$.
- **Corollary 1 (`corBasis`)**: The standard basis set $\{0, e_1, \ldots, e_{p-1}\} \subset
  \mathbb{Z}^{p-1}$ is both tiling and spectral in $\mathbb{Z}^{p-1}$.
- **Theorem 2 (`thmMain2`)**: Any $p$ points in general linear position (`InGeneralLinearPosition`)
  in $\mathbb{Z}^d$ (which automatically satisfy $d \ge p - 1$ by `inGeneralLinearPosition_dim_le`)
  are both tiling and spectral in $\mathbb{Z}^d$.
- **Tightness and non-vacuity**: `tightness_collinear_not_tile` proves
  $\{0, 3, 4\} \subset \mathbb{Z}$ does not tile $\mathbb{Z}$, and
  `intendedDomain_nonVacuity_witness` verifies all hypotheses and conclusions on the
  non-unimodular triangle $\{(0,0), (2,0), (0,3)\} \subset \mathbb{Z}^2$.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2509_23752

/-! ### General Linear Position and Affine Independence -/

section GeneralLinearPosition

private lemma linearIndependent_int_iff_rat {ι : Type*} [Finite ι] {d : ℕ}
    (f : ι → (Fin d → ℤ)) :
    LinearIndependent ℤ f ↔ LinearIndependent ℚ (fun i j ↦ (f i j : ℚ)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let fQ : ι → (Fin d → ℚ) := fun i j ↦ (f i j : ℚ)
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hZ c hc
    let D : ℕ := ∏ i : ι, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let z : ι → ℤ := fun i ↦ (c i).num * ((D / (c i).den : ℕ) : ℤ)
    have hz_eq : ∀ i : ι, (z i : ℚ) = (D : ℚ) * c i := fun i ↦ by
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
      simp only [z, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
      conv_rhs => rw [← Rat.num_div_den (c i)]
      ring
    have hsumZ : ∑ i : ι, z i • f i = 0 := by
      ext j; have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      have hjQ : ((∑ i : ι, z i * f i j : ℤ) : ℚ) = 0 := by
        push_cast
        calc (∑ i : ι, (z i : ℚ) * fQ i j)
            = ∑ i : ι, (D : ℚ) * (c i * fQ i j) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i, mul_assoc]
          _ = (D : ℚ) * ∑ i : ι, c i * fQ i j := (Finset.mul_sum _ _ _).symm
          _ = 0 := by rw [hj, mul_zero]
      exact Int.cast_eq_zero.mp hjQ
    have hz0 := hZ z hsumZ
    intro i; exact (mul_eq_zero.mp (by rw [← hz_eq i, hz0 i, Int.cast_zero])).resolve_left hD_ne
  · intro hQ c hc
    have hsumQ : ∑ i : ι, (c i : ℚ) • fQ i = 0 := by
      ext j; have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
        Pi.zero_apply] at hj ⊢
      have hjZ : (∑ i : ι, c i * f i j : ℤ) = 0 := hj
      have hjQ : ((∑ i : ι, c i * f i j : ℤ) : ℚ) = 0 := by rw [hjZ, Int.cast_zero]
      push_cast at hjQ; exact hjQ
    intro i; exact Int.cast_eq_zero.mp (hQ (fun i ↦ (c i : ℚ)) hsumQ i)

/-- A finite set $A \subset \mathbb{Z}^d$ is in *general linear position*
(`InGeneralLinearPosition`) if for every $a_0 \in A$, the $p - 1$ difference vectors
$\{a - a_0 : a \in A \setminus \{a_0\}\}$ are $\mathbb{Z}$-linearly independent in
$\mathbb{Z}^d$. -/
def InGeneralLinearPosition {d : ℕ} (A : Finset (Fin d → ℤ)) : Prop :=
  ∀ a₀ ∈ A, LinearIndependent ℤ (fun a : {x // x ∈ A.erase a₀} ↦ a.1 - a₀)

/-- Definitional equation for `InGeneralLinearPosition`. -/
theorem inGeneralLinearPosition_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    InGeneralLinearPosition A ↔
      ∀ a₀ ∈ A, LinearIndependent ℤ (fun a : {x // x ∈ A.erase a₀} ↦ a.1 - a₀) := Iff.rfl

private lemma linearIndependent_base_iff_affineIndependent {d : ℕ}
    (A : Finset (Fin d → ℤ)) {a₀ : Fin d → ℤ} (ha₀ : a₀ ∈ A) :
    LinearIndependent ℤ (fun a : {x // x ∈ A.erase a₀} ↦ a.1 - a₀) ↔
      AffineIndependent ℚ (fun a : A ↦ fun j : Fin d ↦ (a.1 j : ℚ)) := by
  let pQ : A → (Fin d → ℚ) := fun a j ↦ (a.1 j : ℚ)
  rw [affineIndependent_iff_linearIndependent_vsub ℚ pQ ⟨a₀, ha₀⟩]
  let e : {x // x ∈ A.erase a₀} ≃ {y : A // y ≠ ⟨a₀, ha₀⟩} :=
    { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
        fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp :
      (fun x : {x // x ∈ A.erase a₀} ↦ pQ (e x).1 -ᵥ pQ ⟨a₀, ha₀⟩) =
        (fun x : {x // x ∈ A.erase a₀} ↦ fun j : Fin d ↦ ((x.1 - a₀) j : ℚ)) := by
    ext x j; simp [pQ, e]
  rw [linearIndependent_int_iff_rat, ← hcomp]
  exact linearIndependent_equiv (R := ℚ) (M := Fin d → ℚ) e
    (f := fun y : {y : A // y ≠ ⟨a₀, ha₀⟩} ↦ pQ y.1 -ᵥ pQ ⟨a₀, ha₀⟩)

/-- Equivalence between `InGeneralLinearPosition A` and rational `AffineIndependent ℚ` of the
points of $A$ in $\mathbb{Q}^d$. -/
theorem inGeneralLinearPosition_iff_affineIndependent {d : ℕ} (A : Finset (Fin d → ℤ)) :
    InGeneralLinearPosition A ↔
      AffineIndependent ℚ (fun a : A ↦ fun j : Fin d ↦ (a.1 j : ℚ)) := by
  constructor
  · intro hgp
    by_cases hne : A.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      exact (linearIndependent_base_iff_affineIndependent A ha₀).mp (hgp a₀ ha₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact affineIndependent_of_subsingleton ℚ _
  · intro haff a₀ ha₀; exact (linearIndependent_base_iff_affineIndependent A ha₀).mpr haff

/-- Checking linear independence of difference vectors from a single basepoint $a_0 \in A$
suffices for `InGeneralLinearPosition A`. -/
theorem inGeneralLinearPosition_of_exists {d : ℕ} (A : Finset (Fin d → ℤ))
    (a₀ : Fin d → ℤ) (ha₀ : a₀ ∈ A)
    (hlin : LinearIndependent ℤ (fun a : {x // x ∈ A.erase a₀} ↦ a.1 - a₀)) :
    InGeneralLinearPosition A :=
  (inGeneralLinearPosition_iff_affineIndependent A).mpr
    ((linearIndependent_base_iff_affineIndependent A ha₀).mp hlin)

/-- Dimension lower bound for general linear position: any $p$ points in general linear position
in $\mathbb{Z}^d$ satisfy $p - 1 \le d$. -/
theorem inGeneralLinearPosition_dim_le {d p : ℕ} (A : Finset (Fin d → ℤ))
    (hcard : A.card = p) (hgp : InGeneralLinearPosition A) : p - 1 ≤ d := by
  by_cases hp1 : p ≤ 1
  · omega
  · have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hlinQ :
        LinearIndependent ℚ
          (fun a : {x // x ∈ A.erase a₀} ↦ fun j : Fin d ↦ ((a.1 - a₀) j : ℚ)) :=
      (linearIndependent_int_iff_rat _).mp (hgp a₀ ha₀)
    have hle := hlinQ.fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_erase_of_mem ha₀, hcard, Module.finrank_fin_fun ℚ] at hle
    exact hle

end GeneralLinearPosition

/-! ### Lemma 6 (`LmSimplex`): Simplex Tiles and Spectra in `ℤ_p^{p-1}` -/

section Lemma6

/-- Canonical simplex set
$A = \{0, (1,0,\ldots,0), (0,2,0,\ldots,0), \ldots, (0,\ldots,0,p-1)\} \subseteq \mathbb{Z}_p^{p-1}$
(`LmSimplex`). -/
def simplexTorusSet (p : ℕ) : Finset (Fin (p - 1) → ZMod p) :=
  insert 0 (Finset.univ.image fun i : Fin (p - 1) ↦ Pi.single i ((i.val + 1 : ℕ) : ZMod p))

/-- Definitional equation for `simplexTorusSet`. -/
theorem simplexTorusSet_def (p : ℕ) :
    simplexTorusSet p =
      insert 0 (Finset.univ.image fun i : Fin (p - 1) ↦ Pi.single i ((i.val + 1 : ℕ) : ZMod p)) :=
  rfl

private lemma simplexTorusSet_card {p : ℕ} (hp : Nat.Prime p) :
    (simplexTorusSet p).card = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp1 : 1 ≤ p := hp.pos
  let f : Fin (p - 1) → (Fin (p - 1) → ZMod p) :=
    fun i ↦ Pi.single i ((i.val + 1 : ℕ) : ZMod p)
  have hne0 : ∀ i : Fin (p - 1), ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun i h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : p ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) h0; omega
  have h0_notMem : (0 : Fin (p - 1) → ZMod p) ∉ Finset.univ.image f := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
    exact hne0 i (by simpa [f] using congrFun hi i)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hii := congrFun hij i
    simp only [f, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hii
    exact hne0 i hii
  rw [simplexTorusSet, Finset.card_insert_of_notMem h0_notMem,
    Finset.card_image_of_injective Finset.univ hfinj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Simplex tiling and spectrality (`LmSimplex`): for every prime number $p$, the simplex set
$A = \{0, (1,0,\ldots,0), (0,2,0,\ldots,0), \ldots, (0,\ldots,0,p-1)\}$ is both tiling and
spectral in $\mathbb{Z}_p^{p-1}$. -/
theorem lmSimplex {p : ℕ} (hp : Nat.Prime p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (∃ B : Finset (Fin (p - 1) → ZMod p), IsTorusTilingPair (simplexTorusSet p) B) ∧
    (∃ S : Finset (Fin (p - 1) → ZMod p), IsTorusSpectralPair (simplexTorusSet p) S) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  let i₀ : Fin (p - 1) := ⟨0, hn_pos⟩
  let x : Fin (p - 1) → ZMod p := fun _ ↦ 1
  let f : Fin (p - 1) → (Fin (p - 1) → ZMod p) :=
    fun i ↦ Pi.single i ((i.val + 1 : ℕ) : ZMod p)
  have hne0 : ∀ i : Fin (p - 1), ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun i h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : p ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) h0; omega
  have h0_notMem : (0 : Fin (p - 1) → ZMod p) ∉ Finset.univ.image f := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
    exact hne0 i (by simpa [f] using congrFun hi i)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hii := congrFun hij i
    simp only [f, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hii
    exact hne0 i hii
  let ψ : AddChar (ZMod p) ℂ :=
    { toFun := fun z ↦ (ZMod.toCircle z : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun y z ↦ by rw [AddChar.map_add_eq_mul, Circle.coe_mul] }
  have hψ : ψ ≠ 1 := fun h ↦ by
    have hv : ψ 1 = 1 := by rw [h]; rfl
    have hto : ZMod.toCircle (1 : ZMod p) = ZMod.toCircle (0 : ZMod p) :=
      Circle.ext (by rw [AddChar.map_zero_eq_one, Circle.coe_one]; simpa [ψ] using hv)
    exact one_ne_zero (ZMod.injective_toCircle hto)
  have hsum_std : (∑ z : ZMod p, (ZMod.toCircle z : ℂ)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one hψ
  let e : Option (Fin (p - 1)) ≃ ZMod p :=
    { toFun := fun o ↦ match o with | none => 0 | some i => ((i.val + 1 : ℕ) : ZMod p)
      invFun := fun z ↦ if hz : z = 0 then none else some ⟨z.val - 1, by
        have hlt : z.val < p := ZMod.val_lt z
        have hnz : z.val ≠ 0 := fun h ↦ hz ((ZMod.val_eq_zero z).mp h); omega⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some i =>
          have hlt : i.val + 1 < p := by omega
          simp only [hne0 i, ↓reduceDIte]
          refine congrArg some (Fin.ext ?_); dsimp only
          rw [ZMod.val_natCast_of_lt hlt]; omega
      right_inv := fun z ↦ by
        by_cases hz : z = 0
        · subst hz; simp
        · simp only [hz, ↓reduceDIte]
          have hnz : z.val ≠ 0 := fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hnz), ZMod.natCast_zmod_val] }
  have hhat_line : ∀ c : ZMod p, c ≠ 0 →
      torusHat p (setIndC (simplexTorusSet p)) (c • x) = 0 := by
    intro c hc; rw [torusHat_apply]
    have hite :
        (∑ y : Fin (p - 1) → ZMod p,
            setIndC (simplexTorusSet p) y * piComplexAddChar p (c • x) y) =
          ∑ y : Fin (p - 1) → ZMod p,
            if y ∈ simplexTorusSet p then piComplexAddChar p (c • x) y else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ simplexTorusSet p <;> simp [hy]
    rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem, simplexTorusSet,
      Finset.sum_insert h0_notMem, Finset.sum_image (fun i _ j _ hij ↦ hfinj hij)]
    have h0_term : piComplexAddChar p (c • x) 0 = (ZMod.toCircle (c * 0) : ℂ) := by
      rw [piComplexAddChar_zero_right, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one]
    have hi_term : ∀ i : Fin (p - 1),
        piComplexAddChar p (c • x) (f i) =
          (ZMod.toCircle (c * ((i.val + 1 : ℕ) : ZMod p)) : ℂ) := fun i ↦ by
      rw [piComplexAddChar_apply, ZMod.piCircleAddChar_apply]; congr 2
      simp only [f, Pi.smul_apply, smul_eq_mul, x, mul_one, Pi.single_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h0_term]; simp_rw [hi_term]
    have hopt :
        (ZMod.toCircle (c * 0) : ℂ) +
            ∑ i : Fin (p - 1), (ZMod.toCircle (c * ((i.val + 1 : ℕ) : ZMod p)) : ℂ) =
          ∑ o : Option (Fin (p - 1)), (ZMod.toCircle (c * e o) : ℂ) :=
      (Fintype.sum_option fun o : Option (Fin (p - 1)) ↦ (ZMod.toCircle (c * e o) : ℂ)).symm
    have he_sum :
        (∑ o : Option (Fin (p - 1)), (ZMod.toCircle (c * e o) : ℂ)) =
          ∑ z : ZMod p, (ZMod.toCircle (c * z) : ℂ) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hmul_sum :
        (∑ z : ZMod p, (ZMod.toCircle (c * z) : ℂ)) = ∑ w : ZMod p, (ZMod.toCircle w : ℂ) :=
      Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ ↦ rfl
    exact (hopt.trans he_sum).trans (hmul_sum.trans hsum_std)
  let S : Finset (Fin (p - 1) → ZMod p) := Finset.univ.image fun c : ZMod p ↦ c • x
  have hS_inj : Function.Injective (fun c : ZMod p ↦ c • x) := fun c₁ c₂ h ↦ by
    simpa [x] using congrFun h i₀
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective Finset.univ hS_inj, Finset.card_univ, ZMod.card]
  have hspec : IsTorusSpectralPair (simplexTorusSet p) S := by
    have hne : (simplexTorusSet p).Nonempty := Finset.insert_nonempty _ _
    rw [isTorusSpectralPair_iff hne]
    refine ⟨(simplexTorusSet_card hp).trans hS_card.symm, fun ξ hξ ↦ ?_⟩
    rw [Finset.mem_coe, mem_diffSet_iff] at hξ
    rcases hξ with ⟨s₁, hs₁, s₂, hs₂, hne', rfl⟩
    rcases Finset.mem_image.mp hs₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨c₂, _, rfl⟩
    rw [mem_zeroSet_iff, ← sub_smul]
    exact hhat_line (c₁ - c₂) (fun h ↦ hne' (by rw [sub_eq_zero.mp h]))
  let H : AddSubgroup (Fin (p - 1) → ZMod p) :=
    { carrier := {y | ∃ c : ZMod p, y = c • x}
      zero_mem' := ⟨0, (zero_smul (ZMod p) x).symm⟩
      add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, (add_smul c₁ c₂ x).symm⟩
      neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, (neg_smul c x).symm⟩ }
  let B : Finset (Fin (p - 1) → ZMod p) := Finset.univ.filter (· ∈ perpSubgroup H)
  have hperp_iff : ∀ b : Fin (p - 1) → ZMod p, b ∈ perpSubgroup H ↔ b ⬝ᵥ x = 0 := fun b ↦ by
    rw [mem_perpSubgroup_iff]
    refine ⟨fun h ↦ h x ⟨1, (one_smul (ZMod p) x).symm⟩, ?_⟩
    rintro hb _ ⟨c, rfl⟩; rw [dotProduct_smul, hb, smul_zero]
  let φ : (Fin (p - 1) → ZMod p) →+ ZMod p :=
    { toFun := fun b ↦ b ⬝ᵥ x
      map_zero' := zero_dotProduct x
      map_add' := fun b₁ b₂ ↦ add_dotProduct b₁ b₂ x }
  have hφ_ker : φ.ker = perpSubgroup H := by
    ext b; rw [AddMonoidHom.mem_ker, hperp_iff b]; rfl
  have hφ_surj : Function.Surjective φ := fun c ↦ ⟨Pi.single i₀ c, by simp [φ, x]⟩
  have hquot_card : Nat.card ((Fin (p - 1) → ZMod p) ⧸ perpSubgroup H) = p := by
    rw [← hφ_ker]
    have h1 := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rwa [Nat.card_zmod] at h1
  have hB_card_mul : (simplexTorusSet p).card * B.card = p ^ (p - 1) := by
    have hB_nat : B.card = Nat.card (perpSubgroup H) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hlag : Nat.card (perpSubgroup H) *
        Nat.card ((Fin (p - 1) → ZMod p) ⧸ perpSubgroup H) =
        Nat.card (Fin (p - 1) → ZMod p) := by
      rw [← AddSubgroup.index_eq_card (perpSubgroup H)]
      exact AddSubgroup.card_mul_index (perpSubgroup H)
    rw [hquot_card, mul_comm] at hlag
    have htot : Nat.card (Fin (p - 1) → ZMod p) = p ^ (p - 1) := by simp
    rw [simplexTorusSet_card hp, hB_nat, hlag, htot]
  have hperp_perp : perpSubgroup (perpSubgroup H) = H := by
    apply le_antisymm
    · rintro y hy; rw [mem_perpSubgroup_iff] at hy; refine ⟨y i₀, ?_⟩; ext i
      let b : Fin (p - 1) → ZMod p := Pi.single i₀ 1 - Pi.single i 1
      have hb : b ∈ perpSubgroup H := by rw [hperp_iff]; simp [b, sub_dotProduct, x]
      have hyb := hy b hb
      simp only [b, dotProduct_sub, dotProduct_single, mul_one, sub_eq_zero] at hyb
      simp [x, hyb]
    · rintro h hh b hb; rw [dotProduct_comm]; exact (mem_perpSubgroup_iff H b).mp hb h hh
  have hB_hat : ∀ ξ : Fin (p - 1) → ZMod p,
      torusHat p (setIndC B) ξ =
        (Nat.card (perpSubgroup H) : ℂ) * ((H : Set (Fin (p - 1) → ZMod p)).indicator 1 ξ) := by
    intro ξ
    have hind : setIndC B = ((perpSubgroup H : AddSubgroup (Fin (p - 1) → ZMod p)) :
        Set (Fin (p - 1) → ZMod p)).indicator 1 := by
      ext y; by_cases hy : y ∈ perpSubgroup H
      · have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
        simp [hyB, hy]
      · have hyB : y ∉ B := fun h ↦ hy (Finset.mem_filter.mp h).2
        simp [hyB, hy]
    rw [hind, poisson_summation_subgroup (perpSubgroup H) ξ, hperp_perp]
  have htile : IsTorusTilingPair (simplexTorusSet p) B := by
    rw [isTorusTilingPair_iff]
    refine ⟨hB_card_mul, fun ξ hξ ↦ ?_⟩
    rw [Finset.mem_coe, mem_diffSet_univ_iff] at hξ
    by_cases hξH : ξ ∈ H
    · rcases hξH with ⟨c, rfl⟩
      exact Or.inl ((mem_zeroSet_iff _ _).mpr (hhat_line c fun h ↦ hξ (by rw [h, zero_smul])))
    · refine Or.inr ((mem_zeroSet_iff _ _).mpr ?_)
      rw [hB_hat ξ, Set.indicator_of_notMem hξH, mul_zero]
  exact ⟨⟨B, htile⟩, ⟨S, hspec⟩⟩

end Lemma6

/-! ### Corollary 1 (`CorBasis`): Standard Basis Set in `ℤ^{p-1}` -/

section Corollary1

/-- Standard basis set $\{0, e_1, \ldots, e_{p-1}\} \subseteq \mathbb{Z}_p^{p-1}$ on the discrete
torus. -/
def basisTorusSet (p : ℕ) : Finset (Fin (p - 1) → ZMod p) :=
  insert 0 (Finset.univ.image fun i : Fin (p - 1) ↦ Pi.single i 1)

/-- Definitional equation for `basisTorusSet`. -/
theorem basisTorusSet_def (p : ℕ) :
    basisTorusSet p = insert 0 (Finset.univ.image fun i : Fin (p - 1) ↦ Pi.single i 1) :=
  rfl

/-- Standard basis set $\{0, e_1, \ldots, e_{p-1}\} \subset \mathbb{Z}^{p-1}$ (`CorBasis`). -/
def basisLatticeSet (p : ℕ) : Finset (Fin (p - 1) → ℤ) :=
  insert 0 (Finset.univ.image fun i : Fin (p - 1) ↦ Pi.single i 1)

/-- Definitional equation for `basisLatticeSet`. -/
theorem basisLatticeSet_def (p : ℕ) :
    basisLatticeSet p = insert 0 (Finset.univ.image fun i : Fin (p - 1) ↦ Pi.single i 1) :=
  rfl

/-- Cardinality of `basisLatticeSet p` is $p$ when $p$ is prime. -/
theorem basisLatticeSet_card {p : ℕ} (hp : Nat.Prime p) :
    (basisLatticeSet p).card = p := by
  have hp1 : 1 ≤ p := hp.pos
  let f : Fin (p - 1) → (Fin (p - 1) → ℤ) := fun i ↦ Pi.single i 1
  have h0_notMem : (0 : Fin (p - 1) → ℤ) ∉ Finset.univ.image f := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
    have hii := congrFun hi i; simp [f] at hii
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have hii := congrFun hij i; simp [f, Pi.single_eq_of_ne hne] at hii
  rw [basisLatticeSet, Finset.card_insert_of_notMem h0_notMem,
    Finset.card_image_of_injective Finset.univ hfinj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Standard basis tiling and spectrality (`CorBasis`): for every prime number $p$, the set
$\{0, e_1, \ldots, e_{p-1}\} \subset \mathbb{Z}^{p-1}$ is both tiling and spectral in
$\mathbb{Z}^{p-1}$. -/
theorem corBasis {p : ℕ} (hp : Nat.Prime p) :
    IsLatticeTile (basisLatticeSet p) ∧ IsLatticeSpectral (basisLatticeSet p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨B, htileB⟩, _⟩ := lmSimplex hp
  let d : Fin (p - 1) → ZMod p := fun i ↦ ((i.val + 1 : ℕ) : ZMod p)
  have hd_ne : ∀ i : Fin (p - 1), d i ≠ 0 := fun i h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : p ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) h0; omega
  let D : (Fin (p - 1) → ZMod p) ≃+ (Fin (p - 1) → ZMod p) :=
    { toFun := fun x i ↦ d i * x i
      invFun := fun y i ↦ (d i)⁻¹ * y i
      left_inv := fun x ↦ funext fun i ↦ by
        simp only [← mul_assoc, inv_mul_cancel₀ (hd_ne i), one_mul]
      right_inv := fun y ↦ funext fun i ↦ by
        simp only [← mul_assoc, mul_inv_cancel₀ (hd_ne i), one_mul]
      map_add' := fun x y ↦ funext fun i ↦ by simp [mul_add] }
  have hD_single : ∀ i : Fin (p - 1), D (Pi.single i 1) = Pi.single i (d i) := fun i ↦ by
    ext j; by_cases hj : j = i <;> simp [D, hj]
  have hD_img : (simplexTorusSet p).image D.symm = basisTorusSet p := by
    ext y
    simp only [simplexTorusSet, basisTorusSet, Finset.mem_image, Finset.mem_insert,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl (map_zero D.symm)
      · exact Or.inr ⟨i, (D.symm_apply_eq.mpr (hD_single i).symm).symm⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Or.inl rfl, map_zero D.symm⟩
      · exact ⟨Pi.single i (d i), Or.inr ⟨i, rfl⟩, D.symm_apply_eq.mpr (hD_single i).symm⟩
  let B' : Finset (Fin (p - 1) → ZMod p) := B.image D.symm
  have htile_torus : IsTorusTilingPair (basisTorusSet p) B' := by
    have htile' :
        AddSubgroup.IsComplement (D.symm '' (simplexTorusSet p : Set _))
          (D.symm '' (B : Set _)) :=
      (AddSubgroup.isComplement_image_addEquiv_iff D.symm _ _).mpr htileB
    simpa only [← Finset.coe_image, hD_img] using htile'
  have hproj_img : (basisLatticeSet p).image (projMod p) = basisTorusSet p := by
    ext y
    simp only [basisLatticeSet, basisTorusSet, Finset.mem_image, Finset.mem_insert,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl (map_zero (projModHom p (p - 1)))
      · refine Or.inr ⟨i, ?_⟩; ext j; simp [projMod_apply, Pi.single_apply]
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Or.inl rfl, map_zero (projModHom p (p - 1))⟩
      · refine ⟨Pi.single i 1, Or.inr ⟨i, rfl⟩, ?_⟩; ext j; simp [projMod_apply, Pi.single_apply]
  have hcard_torus : (basisTorusSet p).card = p := by
    rw [← hD_img, Finset.card_image_of_injective _ D.symm.injective, simplexTorusSet_card hp]
  have hinj : Set.InjOn (projMod p) (basisLatticeSet p : Set (Fin (p - 1) → ℤ)) :=
    Finset.injOn_of_card_image_eq (by rw [hproj_img, hcard_torus, basisLatticeSet_card hp])
  have htile : IsLatticeTile (basisLatticeSet p) := by
    refine ⟨{x : Fin (p - 1) → ℤ | projMod p x ∈ B'},
      AddSubgroup.isComplement_iff_existsUnique.mpr fun x ↦ ?_⟩
    obtain ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, hab', huniq⟩ :=
      AddSubgroup.isComplement_iff_existsUnique.mp htile_torus (projMod p x)
    rw [← hproj_img] at ha'; rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    have hba : projMod p (x - a) ∈ B' := by
      have hsub : projMod p (x - a) = b' := by
        rw [← projModHom_apply p (p - 1), map_sub, projModHom_apply, projModHom_apply, ← hab']
        abel
      rwa [hsub]
    refine ⟨⟨⟨a, ha⟩, ⟨x - a, hba⟩⟩, add_sub_cancel a x, ?_⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hab₁
    have hmod : projMod p a₁ + projMod p b₁ = projMod p x := by
      change projModHom p (p - 1) a₁ + projModHom p (p - 1) b₁ = projModHom p (p - 1) x
      rw [← map_add (projModHom p (p - 1)), hab₁]
    have hpair :
        (⟨⟨projMod p a₁, hproj_img.symm ▸ Finset.mem_image_of_mem _ ha₁⟩, ⟨projMod p b₁, hb₁⟩⟩ :
          basisTorusSet p × B') =
          ⟨⟨projMod p a, hproj_img.symm ▸ Finset.mem_image_of_mem _ ha⟩, ⟨b', hb'⟩⟩ :=
      (huniq _ hmod).trans (huniq _ hab').symm
    have ha_eq : a₁ = a :=
      hinj ha₁ ha (congrArg (fun q : basisTorusSet p × B' ↦ q.1.1) hpair)
    subst ha_eq; obtain rfl : b₁ = x - a₁ := eq_sub_of_add_eq' hab₁; rfl
  exact ⟨htile, thmMain hp (basisLatticeSet p) (basisLatticeSet_card hp) htile⟩

end Corollary1

/-! ### Theorem 2 (`ThmMain2`): General Linear Position Implies Tiling and Spectral -/

section Theorem2

private lemma isLatticeTile_image_of_injective_addHom {d₁ d₂ : ℕ}
    (φ : (Fin d₁ → ℤ) →+ (Fin d₂ → ℤ)) (hφ : Function.Injective φ)
    (A : Finset (Fin d₁ → ℤ)) (htile : IsLatticeTile A) :
    IsLatticeTile (A.image φ) := by
  classical
  rcases htile with ⟨B₁, hB₁⟩
  rw [AddSubgroup.isComplement_iff_existsUnique] at hB₁
  let L : AddSubgroup (Fin d₂ → ℤ) := φ.range
  let B₂ : Set (Fin d₂ → ℤ) :=
    {y | ∃ b₁ ∈ B₁, ∃ q : (Fin d₂ → ℤ) ⧸ L, y = φ b₁ + Quotient.out q}
  refine ⟨B₂, AddSubgroup.isComplement_iff_existsUnique.mpr fun y ↦ ?_⟩
  let q₀ : (Fin d₂ → ℤ) ⧸ L := QuotientAddGroup.mk y
  let r₀ : Fin d₂ → ℤ := Quotient.out q₀
  have hmemL : y - r₀ ∈ L := by
    have hmk : QuotientAddGroup.mk r₀ = QuotientAddGroup.mk y := Quotient.out_eq' q₀
    rw [QuotientAddGroup.eq] at hmk
    rwa [show y - r₀ = -r₀ + y from add_comm y (-r₀)]
  obtain ⟨x, hx⟩ := hmemL
  obtain ⟨⟨⟨a, ha⟩, ⟨b₁, hb₁⟩⟩, hab₁, huniq⟩ := hB₁ x
  have hdecomp : φ a + (φ b₁ + r₀) = y := by
    calc φ a + (φ b₁ + r₀) = (φ a + φ b₁) + r₀ := (add_assoc _ _ _).symm
      _ = φ (a + b₁) + r₀ := by rw [← map_add φ a b₁]
      _ = (y - r₀) + r₀ := by rw [hab₁, hx]
      _ = y := sub_add_cancel y r₀
  refine ⟨⟨⟨φ a, Finset.mem_image_of_mem φ ha⟩, ⟨φ b₁ + r₀, b₁, hb₁, q₀, rfl⟩⟩, hdecomp, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨y', b₁', hb₁', q₁, rfl⟩⟩ hsum
  rcases Finset.mem_image.mp ha' with ⟨a₁, ha₁, rfl⟩
  let r₁ : Fin d₂ → ℤ := Quotient.out q₁
  change φ a₁ + (φ b₁' + r₁) = y at hsum
  have hmemL₁ : y - r₁ ∈ L := ⟨a₁ + b₁', by
    rw [map_add φ a₁ b₁']
    calc φ a₁ + φ b₁' = (φ a₁ + (φ b₁' + r₁)) - r₁ := by abel
      _ = y - r₁ := by rw [hsum]⟩
  have hq_eq : q₁ = q₀ := by
    have hmk : (QuotientAddGroup.mk r₁ : (Fin d₂ → ℤ) ⧸ L) = QuotientAddGroup.mk y := by
      rw [QuotientAddGroup.eq]; rwa [show -r₁ + y = y - r₁ by abel]
    exact (Quotient.out_eq' q₁).symm.trans hmk
  subst hq_eq
  have hx₁ : φ (a₁ + b₁') = φ x := by
    rw [map_add φ a₁ b₁', hx]
    calc φ a₁ + φ b₁' = (φ a₁ + (φ b₁' + r₀)) - r₀ := by abel
      _ = y - r₀ := by rw [hsum]
  have hpair :
      (⟨⟨a₁, ha₁⟩, ⟨b₁', hb₁'⟩⟩ : A × B₁) = ⟨⟨a, ha⟩, ⟨b₁, hb₁⟩⟩ :=
    (huniq ⟨⟨a₁, ha₁⟩, ⟨b₁', hb₁'⟩⟩ (hφ hx₁)).trans (huniq ⟨⟨a, ha⟩, ⟨b₁, hb₁⟩⟩ hab₁).symm
  obtain rfl : a₁ = a := congrArg (fun p : A × B₁ ↦ p.1.1) hpair
  obtain rfl : b₁' = b₁ := congrArg (fun p : A × B₁ ↦ p.2.1) hpair
  rfl

/-- General linear position tiling and spectrality (`ThmMain2`): any $p$ points in general
linear position in $\mathbb{Z}^d$ (with $p$ prime; note $p - 1 \le d$ holds automatically by
`inGeneralLinearPosition_dim_le`) must be both tiling and spectral in $\mathbb{Z}^d$. -/
theorem thmMain2 {d p : ℕ} (hp : Nat.Prime p)
    (A : Finset (Fin d → ℤ)) (hcard : A.card = p)
    (hgp : InGeneralLinearPosition A) :
    IsLatticeTile A ∧ IsLatticeSpectral A := by
  classical
  have hA_ne : A.Nonempty := Finset.card_pos.mp (hcard ▸ hp.pos)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let A₀ : Finset (Fin d → ℤ) := A.image (· - a₀)
  have hcard_erase : Fintype.card {x // x ∈ A.erase a₀} = p - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ha₀, hcard]
  let e_erase : Fin (p - 1) ≃ {x // x ∈ A.erase a₀} :=
    (Fintype.equivFinOfCardEq hcard_erase).symm
  let v : Fin (p - 1) → (Fin d → ℤ) := fun i ↦ (e_erase i).1 - a₀
  have hlin_v : LinearIndependent ℤ v := (linearIndependent_equiv e_erase).mpr (hgp a₀ ha₀)
  let V : (Fin (p - 1) → ℤ) →+ (Fin d → ℤ) :=
    { toFun := fun y ↦ ∑ i : Fin (p - 1), y i • v i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  have hV_inj : Function.Injective V := by
    rw [injective_iff_map_eq_zero]
    intro y hy; exact funext ((Fintype.linearIndependent_iff.mp hlin_v) y hy)
  have hV_single : ∀ i : Fin (p - 1), V (Pi.single i 1) = v i := fun i ↦ by
    simp [V, Pi.single_apply]
  have himg_eq : (basisLatticeSet p).image V = A₀ := by
    ext y
    simp only [basisLatticeSet, A₀, Finset.mem_image, Finset.mem_insert,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl | ⟨i, rfl⟩, rfl⟩
      · exact ⟨a₀, ha₀, (sub_self a₀).trans (map_zero V).symm⟩
      · exact ⟨(e_erase i).1, (Finset.mem_erase.mp (e_erase i).2).2, (hV_single i).symm⟩
    · rintro ⟨a, ha, rfl⟩
      by_cases haa₀ : a = a₀
      · subst haa₀; exact ⟨0, Or.inl rfl, (map_zero V).trans (sub_self a).symm⟩
      · let i : Fin (p - 1) := e_erase.symm ⟨a, Finset.mem_erase.mpr ⟨haa₀, ha⟩⟩
        refine ⟨Pi.single i 1, Or.inr ⟨i, rfl⟩, ?_⟩
        rw [hV_single i]; simp [v, i]
  have htile_A₀ : IsLatticeTile A₀ := by
    rw [← himg_eq]
    exact isLatticeTile_image_of_injective_addHom V hV_inj (basisLatticeSet p) (corBasis hp).1
  have htile_A : IsLatticeTile A := by
    have himgA : A.image (· + (-a₀)) = A₀ := by ext y; simp [A₀, sub_eq_add_neg]
    rw [← himgA] at htile_A₀
    exact (isLatticeTile_translate A (-a₀)).mp htile_A₀
  exact ⟨htile_A, thmMain hp A hcard htile_A⟩

end Theorem2

/-! ### Collinear Tightness Counterexample and Non-Unimodular Intended-Domain Witness -/

section TightnessAndNonVacuity

/-- Tightness of general linear position (`ThmMain2`): for $p = 3$ and $d = 1 < 3 - 1$, the $3$
collinear points $A = \{0, 3, 4\} \subset \mathbb{Z}$ do not tile $\mathbb{Z}$. -/
theorem tightness_collinear_not_tile :
    let u : ℤ → (Fin 1 → ℤ) := fun z _ ↦ z
    let A : Finset (Fin 1 → ℤ) := {u 0, u 3, u 4}
    A.card = 3 ∧ ¬ IsLatticeTile A := by
  intro u A
  have hu_inj : Function.Injective u := fun x y h ↦ congrFun h 0
  have hcard : A.card = 3 := by
    have h03 : u 0 ≠ u 3 := fun h ↦ by have := hu_inj h; omega
    have h04 : u 0 ≠ u 4 := fun h ↦ by have := hu_inj h; omega
    have h34 : u 3 ≠ u 4 := fun h ↦ by have := hu_inj h; omega
    rw [Finset.card_insert_of_notMem (by simp [h03, h04]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  refine ⟨hcard, ?_⟩
  rintro ⟨B, hB⟩
  rw [AddSubgroup.isComplement_iff_existsUnique] at hB
  let P : ℤ → Prop := fun z ↦ u z ∈ B
  have hadd : ∀ x y : ℤ, u x + u y = u (x + y) := fun x y ↦ by ext _; rfl
  have hdisj : ∀ z d : ℤ, d = 1 ∨ d = 3 ∨ d = 4 → P z → ¬ P (z + d) := by
    intro z d hd hz hzd
    rcases hd with rfl | rfl | rfl
    · have h1 : u 4 + u z = u (z + 4) := by rw [hadd, add_comm]
      have h2 : u 3 + u (z + 1) = u (z + 4) := by rw [hadd]; congr 1; omega
      have h34 : u 4 = u 3 := congrArg (fun q : A × B ↦ q.1.1) ((hB (u (z + 4))).unique
        (y₁ := (⟨⟨u 4, by simp [A]⟩, ⟨u z, hz⟩⟩ : A × B))
        (y₂ := (⟨⟨u 3, by simp [A]⟩, ⟨u (z + 1), hzd⟩⟩ : A × B)) h1 h2)
      have := hu_inj h34; omega
    · have h1 : u 3 + u z = u (z + 3) := by rw [hadd, add_comm]
      have h2 : u 0 + u (z + 3) = u (z + 3) := by rw [hadd, zero_add]
      have h03 : u 3 = u 0 := congrArg (fun q : A × B ↦ q.1.1) ((hB (u (z + 3))).unique
        (y₁ := (⟨⟨u 3, by simp [A]⟩, ⟨u z, hz⟩⟩ : A × B))
        (y₂ := (⟨⟨u 0, by simp [A]⟩, ⟨u (z + 3), hzd⟩⟩ : A × B)) h1 h2)
      have := hu_inj h03; omega
    · have h1 : u 4 + u z = u (z + 4) := by rw [hadd, add_comm]
      have h2 : u 0 + u (z + 4) = u (z + 4) := by rw [hadd, zero_add]
      have h04 : u 4 = u 0 := congrArg (fun q : A × B ↦ q.1.1) ((hB (u (z + 4))).unique
        (y₁ := (⟨⟨u 4, by simp [A]⟩, ⟨u z, hz⟩⟩ : A × B))
        (y₂ := (⟨⟨u 0, by simp [A]⟩, ⟨u (z + 4), hzd⟩⟩ : A × B)) h1 h2)
      have := hu_inj h04; omega
  have hcov : ∀ k : ℤ, P k ∨ P (k - 3) ∨ P (k - 4) := by
    intro k; obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hB (u k)
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · refine Or.inl ?_
      have hb_eq : b = u k := by ext j; simpa [u] using congrFun hab j
      change u k ∈ B; rwa [← hb_eq]
    · refine Or.inr (Or.inl ?_)
      have hb_eq : b = u (k - 3) := by
        ext j; have hj := congrFun hab j; simp only [u, Pi.add_apply] at hj ⊢; omega
      change u (k - 3) ∈ B; rwa [← hb_eq]
    · refine Or.inr (Or.inr ?_)
      have hb_eq : b = u (k - 4) := by
        ext j; have hj := congrFun hab j; simp only [u, Pi.add_apply] at hj ⊢; omega
      change u (k - 4) ∈ B; rwa [← hb_eq]
  rcases hcov 4 with h4 | h1 | h0
  · have hn0 : ¬ P 0 := fun h0 ↦ hdisj 0 4 (Or.inr (Or.inr rfl)) h0 h4
    have hn3 : ¬ P 3 := fun h3 ↦ hdisj 3 1 (Or.inl rfl) h3 h4
    have hn5 : ¬ P 5 := hdisj 4 1 (Or.inl rfl) h4
    have hn1 : ¬ P 1 := fun h1 ↦ hdisj 1 3 (Or.inr (Or.inl rfl)) h1 h4
    have hm1 : P (-1) := by rcases hcov 3 with h3 | h0 | hm1 <;> tauto
    have hn2 : ¬ P 2 := hdisj (-1) 3 (Or.inr (Or.inl rfl)) hm1
    rcases hcov 5 with h5 | h2 | h1 <;> tauto
  · have hn2 : ¬ P 2 := hdisj 1 1 (Or.inl rfl) h1
    have hn4 : ¬ P 4 := hdisj 1 3 (Or.inr (Or.inl rfl)) h1
    have hn5 : ¬ P 5 := hdisj 1 4 (Or.inr (Or.inr rfl)) h1
    have hnm2 : ¬ P (-2) := fun hm2 ↦ hdisj (-2) 3 (Or.inr (Or.inl rfl)) hm2 h1
    have hm1 : P (-1) := by rcases hcov 2 with h2 | hm1 | hm2 <;> tauto
    have hn3 : ¬ P 3 := hdisj (-1) 4 (Or.inr (Or.inr rfl)) hm1
    have h6 : P 6 := by rcases hcov 6 with h6 | h3 | h2 <;> tauto
    have hn7 : ¬ P 7 := hdisj 6 1 (Or.inl rfl) h6
    rcases hcov 7 with h7 | h4 | h3 <;> tauto
  · have hn1 : ¬ P 1 := hdisj 0 1 (Or.inl rfl) h0
    have hn3 : ¬ P 3 := hdisj 0 3 (Or.inr (Or.inl rfl)) h0
    have hn4 : ¬ P 4 := hdisj 0 4 (Or.inr (Or.inr rfl)) h0
    rcases hcov 5 with h5 | h2 | h1
    · have hn2 : ¬ P 2 := fun h2 ↦ hdisj 2 3 (Or.inr (Or.inl rfl)) h2 h5
      have hn6 : ¬ P 6 := hdisj 5 1 (Or.inl rfl) h5
      rcases hcov 6 with h6 | h3 | h2 <;> tauto
    · have hnm2 : ¬ P (-2) := fun hm2 ↦ hdisj (-2) 4 (Or.inr (Or.inr rfl)) hm2 h2
      have hm3 : P (-3) := by rcases hcov 1 with h1 | hm2 | hm3 <;> tauto
      exact hdisj (-3) 3 (Or.inr (Or.inl rfl)) hm3 h0
    · exact hn1 h1

/-- Non-degenerate, non-unimodular intended-domain witness (`ThmMain2`):
$A = \{(0, 0), (2, 0), (0, 3)\} \subset \mathbb{Z}^2$ has prime size $3$, is in general linear
position with determinant $|\det| = 6 \ne 1$ (non-unimodular), and is both tiling and spectral in
$\mathbb{Z}^2$. -/
theorem intendedDomain_nonVacuity_witness :
    ∃ A : Finset (Fin 2 → ℤ),
      A.card = 3 ∧
      InGeneralLinearPosition A ∧
      IsLatticeTile A ∧
      IsLatticeSpectral A ∧
      (∀ a₀ ∈ A, ∀ a₁ ∈ A, ∀ a₂ ∈ A,
        a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ →
        |(a₁ 0 - a₀ 0) * (a₂ 1 - a₀ 1) - (a₁ 1 - a₀ 1) * (a₂ 0 - a₀ 0)| ≠ 1) := by
  let p₀ : Fin 2 → ℤ := ![0, 0]
  let p₁ : Fin 2 → ℤ := ![2, 0]
  let p₂ : Fin 2 → ℤ := ![0, 3]
  let A : Finset (Fin 2 → ℤ) := {p₀, p₁, p₂}
  have h01 : p₀ ≠ p₁ := fun h ↦ by have := congrFun h 0; simp [p₀, p₁] at this
  have h02 : p₀ ≠ p₂ := fun h ↦ by have := congrFun h 1; simp [p₀, p₂] at this
  have h12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; simp [p₁, p₂] at this
  have hcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hgp : InGeneralLinearPosition A := by
    refine inGeneralLinearPosition_of_exists A p₀ (by simp [A]) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨a, ha⟩
    have hsum : c ⟨p₁, by simp [A, h01.symm]⟩ • (p₁ - p₀) +
        c ⟨p₂, by simp [A, h02.symm]⟩ • (p₂ - p₀) = 0 := by
      have hbij :
          (∑ x : {x // x ∈ A.erase p₀}, c x • (x.1 - p₀)) =
            ∑ x ∈ ({p₁, p₂} : Finset (Fin 2 → ℤ)),
              if hx : x ∈ A.erase p₀ then c ⟨x, hx⟩ • (x - p₀) else 0 := by
        refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ?_) (fun x _ ↦ ?_)
        · have hx' := x.2
          simp only [A, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with ⟨hx0, h | h | h⟩
          · exact absurd h hx0
          · exact Or.inl h
          · exact Or.inr h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨⟨p₁, Finset.mem_erase.mpr ⟨h01.symm, by simp [A]⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨p₂, Finset.mem_erase.mpr ⟨h02.symm, by simp [A]⟩⟩, Finset.mem_univ _, rfl⟩
        · simp [x.2]
      rw [hbij, Finset.sum_pair h12] at hc; simpa [A, h01.symm, h02.symm] using hc
    have hc0 := congrFun hsum 0
    have hc1 := congrFun hsum 1
    simp only [Pi.add_apply, zsmul_eq_mul, Pi.zero_apply, p₀, p₁, p₂] at hc0 hc1
    have hcp1 : c ⟨p₁, by simp [A, h01.symm]⟩ = 0 :=
      (mul_eq_zero.mp (by simpa using hc0 : c ⟨p₁, by simp [A, h01.symm]⟩ * 2 = 0)).resolve_right
        (by decide)
    have hcp2 : c ⟨p₂, by simp [A, h02.symm]⟩ = 0 :=
      (mul_eq_zero.mp (by simpa using hc1 : c ⟨p₂, by simp [A, h02.symm]⟩ * 3 = 0)).resolve_right
        (by decide)
    simp only [A, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ⟨ha0, rfl | rfl | rfl⟩
    · exact absurd rfl ha0
    · exact hcp1
    · exact hcp2
  obtain ⟨htile, hspec⟩ := thmMain2 (by decide : Nat.Prime 3) A hcard hgp
  refine ⟨A, hcard, hgp, htile, hspec, ?_⟩
  intro a₀ ha₀ a₁ ha₁ a₂ ha₂ h01' h02' h12'
  simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha₀ ha₁ ha₂
  rcases ha₀ with rfl | rfl | rfl <;>
    rcases ha₁ with rfl | rfl | rfl <;>
    rcases ha₂ with rfl | rfl | rfl <;>
    simp_all [p₀, p₁, p₂]

end TightnessAndNonVacuity

end Papers.arxiv_2509_23752
