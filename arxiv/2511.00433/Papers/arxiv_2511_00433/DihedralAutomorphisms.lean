module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Automorphic Subgroups of Finite Groups", arXiv:2511.00433,
   https://arxiv.org/abs/2511.00433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00433.Defs
public import Papers.arxiv_2511_00433.DihedralSubgroups
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Automorphism Group and Poset Isomorphism for $D_n$ ($n \ge 3$)

This module formalizes the dihedral automorphism group and poset-isomorphism results of Ballal and
Halder (`arXiv:2511.00433`, Section 2, Theorems 2.3 and 2.4):

1. **Automorphism group $\mathrm{Aut}(D_n)$ for $n \ge 3$ (Theorem 2.3)**: group isomorphisms
   with `TauCeti.AffineGroup (ZMod n)` and with the $2 \times 2$ upper-triangular matrix group
   `AffineUpperTriangular n` over $\mathbb{Z}/n\mathbb{Z}$.
2. **Order isomorphism $\mathrm{AutCl}(D_n) \simeq_o T(n) \times \mathrm{Bool}$ for $n \ge 3$
   (Theorem 2.4)**: characteristicity of every Type (1) subgroup, collapse of Type (2) subgroups
   onto canonical representatives $\langle r^{n/d}, s \rangle$, and exact order characterization.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

open PaperLib

/-! ### 1. Automorphism Group $\mathrm{Aut}(D_n)$ for $n \ge 3$ (Theorem 2.3) -/

section AutomorphismGroup

/-- For $n \ne 1, 2$, `TauCeti.dihedralRotations n` is characteristic in `DihedralGroup n`. -/
theorem characteristic_dihedralRotations {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (TauCeti.dihedralRotations n).Characteristic := by
  have hmem (φ : MulAut (DihedralGroup n)) (g : DihedralGroup n)
      (hg : g ∈ TauCeti.dihedralRotations n) : φ g ∈ TauCeti.dihedralRotations n := by
    obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
    have hr1 : φ (DihedralGroup.r 1) ∈ TauCeti.dihedralRotations n := by
      rcases hφ : φ (DihedralGroup.r 1) with k | k
      · exact TauCeti.r_mem_dihedralRotations k
      · have hord := MulEquiv.orderOf_eq φ (DihedralGroup.r (1 : ZMod n))
        rw [hφ, DihedralGroup.orderOf_sr, DihedralGroup.orderOf_r_one] at hord
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · omega
        · have : 3 ≤ n := by omega
          omega
    rw [show DihedralGroup.r i = (DihedralGroup.r (1 : ZMod n)) ^ (ZMod.cast i : ℤ) by
      rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast], map_zpow]
    exact zpow_mem hr1 _
  exact ⟨fun φ ↦ by ext x; exact ⟨fun hx ↦ by simpa using hmem φ⁻¹ (φ x) hx, hmem φ x⟩⟩

/-- Underlying endomorphism function of `dihedralAutOfAffine n g`. -/
def dihedralAffineEndFun (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    DihedralGroup n → DihedralGroup n
  | .r i => DihedralGroup.r ((g.right : ZMod n) * i)
  | .sr i => DihedralGroup.sr ((g.right : ZMod n) * i + g.left.toAdd)

/-- Composition law for `dihedralAffineEndFun n`. -/
theorem dihedralAffineEndFun_comp (n : ℕ) (g h : TauCeti.AffineGroup (ZMod n))
    (x : DihedralGroup n) :
    dihedralAffineEndFun n g (dihedralAffineEndFun n h x) = dihedralAffineEndFun n (g * h) x := by
  rcases x with i | i
  · simp only [dihedralAffineEndFun, SemidirectProduct.mul_right, Units.val_mul, mul_assoc]
  · simp only [dihedralAffineEndFun, SemidirectProduct.mul_right, Units.val_mul,
      SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      DihedralGroup.sr.injEq]; ring

/-- For $g = (b, u) \in \mathrm{AffineGroup}(\mathbb{Z}/n\mathbb{Z})$, the automorphism of
`DihedralGroup n` sending $r_i \mapsto r_{ui}$ and $sr_i \mapsto sr_{ui + b}$. -/
def dihedralAutOfAffine (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    MulAut (DihedralGroup n) where
  toFun := dihedralAffineEndFun n g
  invFun := dihedralAffineEndFun n g⁻¹
  left_inv x := (dihedralAffineEndFun_comp n g⁻¹ g x).trans
    (by rw [inv_mul_cancel]; rcases x with i | i <;> simp [dihedralAffineEndFun])
  right_inv x := (dihedralAffineEndFun_comp n g g⁻¹ x).trans
    (by rw [mul_inv_cancel]; rcases x with i | i <;> simp [dihedralAffineEndFun])
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [dihedralAffineEndFun, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; ring
    · simp only [dihedralAffineEndFun, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]; ring
    · simp only [dihedralAffineEndFun, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]; ring
    · simp only [dihedralAffineEndFun, DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]; ring

/-- Evaluation of `dihedralAutOfAffine` on a rotation `DihedralGroup.r i`. -/
@[simp, grind =] theorem dihedralAutOfAffine_r (n : ℕ) (g : TauCeti.AffineGroup (ZMod n))
    (i : ZMod n) :
    dihedralAutOfAffine n g (DihedralGroup.r i) =
      DihedralGroup.r ((g.right : ZMod n) * i) := rfl

/-- Evaluation of `dihedralAutOfAffine` on a reflection `DihedralGroup.sr i`. -/
@[simp, grind =] theorem dihedralAutOfAffine_sr (n : ℕ) (g : TauCeti.AffineGroup (ZMod n))
    (i : ZMod n) :
    dihedralAutOfAffine n g (DihedralGroup.sr i) =
      DihedralGroup.sr ((g.right : ZMod n) * i + g.left.toAdd) := rfl

/-- Group homomorphism `TauCeti.AffineGroup (ZMod n) →* MulAut (DihedralGroup n)`. -/
def dihedralAffineToMulAut (n : ℕ) :
    TauCeti.AffineGroup (ZMod n) →* MulAut (DihedralGroup n) where
  toFun := dihedralAutOfAffine n
  map_one' := MulEquiv.ext fun x ↦ by
    rcases x with i | i <;> simp [dihedralAutOfAffine, dihedralAffineEndFun]
  map_mul' g h := MulEquiv.ext fun x ↦ (dihedralAffineEndFun_comp n g h x).symm

/-- Unfolding equation for `dihedralAffineToMulAut`. -/
@[simp, grind =] theorem dihedralAffineToMulAut_apply (n : ℕ)
    (g : TauCeti.AffineGroup (ZMod n)) :
    dihedralAffineToMulAut n g = dihedralAutOfAffine n g := rfl

/-- For $n \ge 3$, the group isomorphism
`TauCeti.AffineGroup (ZMod n) ≃* MulAut (DihedralGroup n)`. -/
noncomputable def affineMulEquivDihedralAut {n : ℕ} (hn : 3 ≤ n) :
    TauCeti.AffineGroup (ZMod n) ≃* MulAut (DihedralGroup n) := by
  refine MulEquiv.ofBijective (dihedralAffineToMulAut n) ⟨?_, fun φ ↦ ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg; rw [MonoidHom.mem_ker] at hg
    have hsr0 := DFunLike.congr_fun hg (DihedralGroup.sr 0)
    have hr1 := DFunLike.congr_fun hg (DihedralGroup.r 1)
    simp only [dihedralAffineToMulAut_apply, dihedralAutOfAffine_sr, dihedralAutOfAffine_r,
      mul_zero, zero_add, mul_one, MulAut.one_apply, DihedralGroup.sr.injEq,
      DihedralGroup.r.injEq] at hsr0 hr1
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Multiplicative.ext hsr0) (Units.ext hr1))
  · have hchar := characteristic_dihedralRotations (by omega : n ≠ 1) (by omega : n ≠ 2)
    obtain ⟨v, hv⟩ := TauCeti.mem_dihedralRotations_iff.mp
      ((SetLike.ext_iff.mp (hchar.fixed φ) (DihedralGroup.r 1)).mpr
        (TauCeti.r_mem_dihedralRotations 1))
    change φ (DihedralGroup.r 1) = DihedralGroup.r v at hv
    obtain ⟨w, hw⟩ := TauCeti.mem_dihedralRotations_iff.mp
      ((SetLike.ext_iff.mp (hchar.fixed φ⁻¹) (DihedralGroup.r 1)).mpr
        (TauCeti.r_mem_dihedralRotations 1))
    change φ⁻¹ (DihedralGroup.r 1) = DihedralGroup.r w at hw
    have hφ_r (t : ZMod n) : φ (DihedralGroup.r t) = DihedralGroup.r (v * t) := by
      rw [show DihedralGroup.r t = (DihedralGroup.r (1 : ZMod n)) ^ (ZMod.cast t : ℤ) by
        rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast], map_zpow, hv,
        DihedralGroup.r_zpow, ZMod.intCast_zmod_cast]
    have hvw : v * w = 1 :=
      DihedralGroup.r.inj (by rw [← hφ_r, ← hw]; exact φ.apply_symm_apply (DihedralGroup.r 1))
    obtain ⟨b, hb⟩ : ∃ b : ZMod n, φ (DihedralGroup.sr 0) = DihedralGroup.sr b := by
      rcases h : φ (DihedralGroup.sr 0) with b | b
      · exfalso
        exact TauCeti.sr_notMem_dihedralRotations 0
          ((SetLike.ext_iff.mp (hchar.fixed φ) (DihedralGroup.sr 0)).mp (by
            rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, h]
            exact TauCeti.r_mem_dihedralRotations b))
      · exact ⟨b, rfl⟩
    refine ⟨⟨Multiplicative.ofAdd b, ⟨v, w, hvw, mul_comm v w ▸ hvw⟩⟩, MulEquiv.ext fun x ↦ ?_⟩
    rcases x with i | i
    · exact (hφ_r i).symm
    · simp only [dihedralAffineToMulAut_apply, dihedralAutOfAffine_sr, toAdd_ofAdd]
      rw [show DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i by
        rw [DihedralGroup.sr_mul_r, zero_add],
        map_mul, hb, hφ_r, DihedralGroup.sr_mul_r, add_comm (v * i) b]

/-- Evaluation of `affineMulEquivDihedralAut`. -/
@[simp] theorem affineMulEquivDihedralAut_apply {n : ℕ} (hn : 3 ≤ n)
    (g : TauCeti.AffineGroup (ZMod n)) :
    affineMulEquivDihedralAut hn g = dihedralAutOfAffine n g := rfl

/-- For $n \ge 3$, the group isomorphism
`MulAut (DihedralGroup n) ≃* TauCeti.AffineGroup (ZMod n)`. -/
noncomputable def dihedralAutMulEquivAffine {n : ℕ} (hn : 3 ≤ n) :
    MulAut (DihedralGroup n) ≃* TauCeti.AffineGroup (ZMod n) :=
  (affineMulEquivDihedralAut hn).symm

/-- Explicit isomorphism between $\mathrm{Aut}(D_n)$ ($n \ge 3$) and the $2 \times 2$
upper-triangular matrix group `AffineUpperTriangular n` (Theorem 2.3). -/
noncomputable def dihedralAutMulEquivUpperTriangular {n : ℕ} (hn : 3 ≤ n) :
    MulAut (DihedralGroup n) ≃* AffineUpperTriangular n :=
  (dihedralAutMulEquivAffine hn).trans (affineMulEquivUpperTriangular n)

/-- Action of the affine automorphism corresponding to $(b, a)$ on the rotation generator
$r_1$. -/
theorem autOfAffine_r_one (n : ℕ) (b : ZMod n) (a : (ZMod n)ˣ) :
    dihedralAutOfAffine n ⟨Multiplicative.ofAdd b, a⟩ (DihedralGroup.r 1) =
      DihedralGroup.r (a : ZMod n) := by
  simp [dihedralAutOfAffine_r]

/-- Action of the affine automorphism corresponding to $(b, a)$ on the reflection generator
$s = \mathrm{sr}(0)$. -/
theorem autOfAffine_sr_zero (n : ℕ) (b : ZMod n) (a : (ZMod n)ˣ) :
    dihedralAutOfAffine n ⟨Multiplicative.ofAdd b, a⟩ (DihedralGroup.sr 0) =
      DihedralGroup.sr b := by
  simp [dihedralAutOfAffine_sr]

/-- Generator determination of automorphisms of `DihedralGroup n` ($3 \le n$): every
$\varphi \in \mathrm{Aut}(D_n)$ satisfies $\varphi(r) = r^a$ and $\varphi(s) = r^b s$ for unique
$(a, b) \in (\mathbb{Z}/n\mathbb{Z})^\times \times \mathbb{Z}/n\mathbb{Z}$. -/
theorem dihedral_mulAut_existsUnique {n : ℕ} (hn : 3 ≤ n) (φ : MulAut (DihedralGroup n)) :
    ∃! ab : (ZMod n)ˣ × ZMod n,
      φ (DihedralGroup.r 1) = (DihedralGroup.r 1) ^ (ab.1 : ZMod n).val ∧
      φ (DihedralGroup.sr 0) = DihedralGroup.r ab.2 * DihedralGroup.sr 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, rfl⟩ := (affineMulEquivDihedralAut hn).surjective φ
  have happly : affineMulEquivDihedralAut hn g = dihedralAutOfAffine n g :=
    affineMulEquivDihedralAut_apply hn g
  refine ⟨⟨g.right, -g.left.toAdd⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [happly, dihedralAutOfAffine_r, mul_one, DihedralGroup.r_one_pow,
      ZMod.natCast_zmod_val]
  · rw [happly, dihedralAutOfAffine_sr, mul_zero, zero_add, DihedralGroup.r_mul_sr,
      zero_sub, neg_neg]
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [happly, dihedralAutOfAffine_r, mul_one, DihedralGroup.r_one_pow,
      ZMod.natCast_zmod_val, DihedralGroup.r.injEq] at ha
    rw [happly, dihedralAutOfAffine_sr, mul_zero, zero_add, DihedralGroup.r_mul_sr,
      zero_sub, DihedralGroup.sr.injEq] at hb
    exact Prod.ext (Units.ext ha.symm) (neg_eq_iff_eq_neg.mp hb.symm)

end AutomorphismGroup

/-! ### 2. Order Isomorphism $\mathrm{AutCl}(D_n) \simeq_o T(n) \times \mathrm{Bool}$ ($n \ge 3$) -/

section OrderIsoDihedral

/-- Automorphisms of `DihedralGroup n` ($n \ne 1, 2$) preserve membership in the rotation
subgroup `TauCeti.dihedralRotations n`. -/
lemma mem_rotations_map_iff {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    (φ : MulAut (DihedralGroup n)) (g : DihedralGroup n) :
    φ g ∈ TauCeti.dihedralRotations n ↔ g ∈ TauCeti.dihedralRotations n := by
  have hchar := characteristic_dihedralRotations hn1 hn2
  exact ⟨fun hg ↦ by
    have h1 := (SetLike.ext_iff.mp (hchar.fixed φ⁻¹) (φ g)).mpr hg
    simpa using h1,
    fun hg ↦ Subgroup.mem_comap.mp ((SetLike.ext_iff.mp (hchar.fixed φ) g).mpr hg)⟩

/-- For $n \ge 3$ and $d \mid n$, the cyclic rotation subgroup $\langle r^{n / d} \rangle$ is
characteristic in `DihedralGroup n`. -/
theorem characteristic_zpowers_r_div {n d : ℕ} (hn : 3 ≤ n) (hd : d ∣ n) :
    (Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n))).Characteristic := by
  let C := Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n))
  have hCR : C ≤ TauCeti.dihedralRotations n :=
    Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)
  have hmap_eq : ∀ φ : MulAut (DihedralGroup n), C.map φ.toMonoidHom = C := by
    intro φ
    have hmapR : C.map φ.toMonoidHom ≤ TauCeti.dihedralRotations n := by
      rintro _ ⟨x, hx, rfl⟩
      exact (mem_rotations_map_iff (by omega) (by omega) φ x).mpr (hCR hx)
    obtain ⟨_, hCeq⟩ := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations (by omega) hmapR
    have hcard : Nat.card ↥(C.map φ.toMonoidHom) = d :=
      (Nat.card_congr (φ.subgroupMap C).toEquiv).symm.trans (natCard_zpowers_r_div (by omega) hd)
    rw [hCeq, hcard]
  refine ⟨fun φ ↦ ?_⟩
  ext x
  rw [Subgroup.mem_comap]
  have h1 := SetLike.ext_iff.mp (hmap_eq φ) (φ x)
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right] at h1
  exact h1.symm

private lemma zpowers_r_div_map_eq {n d : ℕ} (hn : 3 ≤ n) (hd : d ∣ n)
    (φ : MulAut (DihedralGroup n)) :
    (Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n))).map φ.toMonoidHom =
      Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n)) := by
  have hc := characteristic_zpowers_r_div hn hd
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (SetLike.ext_iff.mp (hc.fixed φ) y).mpr hy
  · intro h
    refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
    exact (SetLike.ext_iff.mp (hc.fixed φ) (φ.symm x)).mp (by simpa using h)

/-- Every Type (2) subgroup `DihedralGroup.dihedralSubgroup n d j` is automorphic to the canonical
representative `DihedralGroup.dihedralSubgroup n d 0` via $r \mapsto r, s \mapsto r^{-j} s$. -/
theorem autRel_dihedralSubgroup_zero (n d : ℕ) (j : ZMod n) :
    AutRel (DihedralGroup.dihedralSubgroup n d j) (DihedralGroup.dihedralSubgroup n d 0) := by
  let φ : MulAut (DihedralGroup n) :=
    dihedralAutOfAffine n ⟨Multiplicative.ofAdd (-j), 1⟩
  refine ⟨φ, ?_⟩
  rw [DihedralGroup.dihedralSubgroup_def, DihedralGroup.dihedralSubgroup_def,
    MonoidHom.map_closure]
  congr 1
  ext g
  simp [φ, dihedralAutOfAffine_r, dihedralAutOfAffine_sr]

/-- Every Type (2) subgroup `dihedralType2Subgroup n d i` is automorphic to the canonical
representative `dihedralType2Subgroup n d 0`. -/
theorem autRel_dihedralType2Subgroup_zero (n d i : ℕ) :
    AutRel (dihedralType2Subgroup n d i) (dihedralType2Subgroup n d 0) := by
  let φ : MulAut (DihedralGroup n) :=
    dihedralAutOfAffine n ⟨Multiplicative.ofAdd (-(i : ZMod n)), 1⟩
  refine ⟨φ, ?_⟩
  rw [dihedralType2Subgroup_def, dihedralType2Subgroup_def, MonoidHom.map_closure]
  congr 1
  ext g
  simp [φ, dihedralAutOfAffine_r, dihedralAutOfAffine_sr]

/-- All Type (2) subgroups with the same rotation order $d \mid n$ are automorphic to each other. -/
theorem autRel_dihedralSubgroup_of_eq (n d : ℕ) (j₁ j₂ : ZMod n) :
    AutRel (DihedralGroup.dihedralSubgroup n d j₁) (DihedralGroup.dihedralSubgroup n d j₂) :=
  autRel_trans (autRel_dihedralSubgroup_zero n d j₁)
    (autRel_symm (autRel_dihedralSubgroup_zero n d j₂))

private lemma zpowers_r_div_le_iff_dvd {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n)) ≤
      Subgroup.zpowers (DihedralGroup.r ((n / d₂ : ℕ) : ZMod n)) ↔ d₁ ∣ d₂ := by
  constructor
  · intro hle
    have hdvd := Subgroup.card_dvd_of_le hle
    rwa [natCard_zpowers_r_div hn hd₁, natCard_zpowers_r_div hn hd₂] at hdvd
  · rintro ⟨k, rfl⟩
    rw [Subgroup.zpowers_le]
    refine ⟨(k : ℤ), ?_⟩
    have hdiv : n / d₁ = (n / (d₁ * k)) * k := by
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
        rw [hk0, mul_zero] at hd₂; exact absurd (Nat.eq_zero_of_zero_dvd hd₂) hn.ne'
      rw [← Nat.div_div_eq_div_mul]
      exact (Nat.div_mul_cancel ((Nat.dvd_div_iff_mul_dvd hd₁).mpr hd₂)).symm
    change (DihedralGroup.r ((n / (d₁ * k) : ℕ) : ZMod n)) ^ (k : ℤ) = _
    rw [DihedralGroup.r_zpow, Int.cast_natCast, ← Nat.cast_mul, ← hdiv]

/-- Ordering between two Type (1) classes in `AutCl (DihedralGroup n)` ($n \ge 3$). -/
theorem autCl_type1_le_type1_iff {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) :
    AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))) ≤
      AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₂ : ℕ) : ZMod n))) ↔ d₁ ∣ d₂ := by
  rw [AutCl.mk_le_mk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [zpowers_r_div_map_eq hn hd₁ φ] at hφ
    exact (zpowers_r_div_le_iff_dvd (by omega) hd₁ hd₂).mp hφ
  · intro hdvd
    refine ⟨1, ?_⟩
    change (Subgroup.zpowers _).map (MonoidHom.id _) ≤ _
    rw [Subgroup.map_id]
    exact (zpowers_r_div_le_iff_dvd (by omega) hd₁ hd₂).mpr hdvd

/-- Ordering between a Type (1) class and a Type (2) class in `AutCl (DihedralGroup n)`
($n \ge 3$). -/
theorem autCl_type1_le_type2_iff {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j : ZMod n) :
    AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))) ≤
      AutCl.mk (DihedralGroup.dihedralSubgroup n d₂ j) ↔ d₁ ∣ d₂ := by
  rw [AutCl.mk_le_mk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [zpowers_r_div_map_eq hn hd₁ φ] at hφ
    have hle_inf : Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n)) ≤
        DihedralGroup.dihedralSubgroup n d₂ j ⊓ TauCeti.dihedralRotations n :=
      le_inf hφ (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _))
    rw [DihedralGroup.dihedralSubgroup_inf_rotations (by omega) hd₂ j] at hle_inf
    exact (zpowers_r_div_le_iff_dvd (by omega) hd₁ hd₂).mp hle_inf
  · intro hdvd
    refine ⟨1, ?_⟩
    change (Subgroup.zpowers _).map (MonoidHom.id _) ≤ _
    rw [Subgroup.map_id]
    exact ((zpowers_r_div_le_iff_dvd (by omega) hd₁ hd₂).mpr hdvd).trans
      (Subgroup.zpowers_le.mpr (DihedralGroup.r_div_mem_dihedralSubgroup n d₂ j))

/-- A Type (2) class is never `≤` a Type (1) class in `AutCl (DihedralGroup n)` ($n \ge 3$). -/
theorem not_autCl_type2_le_type1 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (j : ZMod n) :
    ¬ (AutCl.mk (DihedralGroup.dihedralSubgroup n d₁ j) ≤
      AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₂ : ℕ) : ZMod n)))) := by
  rw [AutCl.mk_le_mk_iff]
  rintro ⟨φ, hφ⟩
  have hmem : φ (DihedralGroup.sr j) ∈
      Subgroup.zpowers (DihedralGroup.r ((n / d₂ : ℕ) : ZMod n)) :=
    hφ (Subgroup.mem_map.mpr
      ⟨DihedralGroup.sr j, DihedralGroup.sr_mem_dihedralSubgroup n d₁ j, rfl⟩)
  have hrot : φ (DihedralGroup.sr j) ∈ TauCeti.dihedralRotations n :=
    Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _) hmem
  exact TauCeti.sr_notMem_dihedralRotations j
    ((mem_rotations_map_iff (by omega) (by omega) φ (DihedralGroup.sr j)).mp hrot)

/-- Ordering between two Type (2) classes in `AutCl (DihedralGroup n)` ($n \ge 3$). -/
theorem autCl_type2_le_type2_iff {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j₁ j₂ : ZMod n) :
    AutCl.mk (DihedralGroup.dihedralSubgroup n d₁ j₁) ≤
      AutCl.mk (DihedralGroup.dihedralSubgroup n d₂ j₂) ↔ d₁ ∣ d₂ := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₁ j₁),
    AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₂ j₂), AutCl.mk_le_mk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    have hrot_le :
        (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))).map φ.toMonoidHom ≤
          DihedralGroup.dihedralSubgroup n d₂ 0 ⊓ TauCeti.dihedralRotations n := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hφ (Subgroup.mem_map.mpr ⟨x,
        Subgroup.zpowers_le.mpr (DihedralGroup.r_div_mem_dihedralSubgroup n d₁ 0) hx, rfl⟩), ?_⟩
      exact (mem_rotations_map_iff (by omega) (by omega) φ x).mpr
        (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _) hx)
    rw [zpowers_r_div_map_eq hn hd₁ φ,
      DihedralGroup.dihedralSubgroup_inf_rotations (by omega) hd₂ 0] at hrot_le
    exact (zpowers_r_div_le_iff_dvd (by omega) hd₁ hd₂).mp hrot_le
  · intro hdvd
    refine ⟨1, ?_⟩
    change (DihedralGroup.dihedralSubgroup n d₁ 0).map (MonoidHom.id _) ≤ _
    rw [Subgroup.map_id, DihedralGroup.dihedralSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ((zpowers_r_div_le_iff_dvd (by omega) hd₁ hd₂).mpr hdvd).trans
        (Subgroup.zpowers_le.mpr (DihedralGroup.r_div_mem_dihedralSubgroup n d₂ 0))
        (Subgroup.mem_zpowers _)
    · exact DihedralGroup.sr_mem_dihedralSubgroup n d₂ 0

/-- For every $n \ge 3$, explicit order isomorphism
`AutCl (DihedralGroup n) ≃o Order.DivisorLattice n × Bool`, sending `[⟨r^{n/d}⟩]` to
`(d, false)` and `[⟨r^{n/d}, r^j s⟩]` to `(d, true)` (Theorem 2.4). -/
noncomputable def AutCl.dihedralOrderIso (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    AutCl (DihedralGroup n) ≃o Order.DivisorLattice n × Bool := by
  classical
  let rotCard (H : Subgroup (DihedralGroup n)) : Order.DivisorLattice n :=
    ⟨Nat.card ↥(H ⊓ TauCeti.dihedralRotations n), Nat.mem_divisors.mpr
      ⟨(DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations (by omega)
        (inf_le_right : H ⊓ TauCeti.dihedralRotations n ≤ TauCeti.dihedralRotations n)).1,
        by omega⟩⟩
  let toDivBool (H : Subgroup (DihedralGroup n)) : Order.DivisorLattice n × Bool :=
    (rotCard H, decide (¬ H ≤ TauCeti.dihedralRotations n))
  have hcongr : ∀ H K : Subgroup (DihedralGroup n), AutRel H K → toDivBool H = toDivBool K := by
    rintro H K ⟨φ, rfl⟩
    have hle_iff : H ≤ TauCeti.dihedralRotations n ↔
        H.map φ.toMonoidHom ≤ TauCeti.dihedralRotations n :=
      ⟨fun hle _ ⟨x, hx, h⟩ ↦ h ▸ (mem_rotations_map_iff (by omega) (by omega) φ x).mpr (hle hx),
        fun hle x hx ↦ (mem_rotations_map_iff (by omega) (by omega) φ x).mp
          (hle (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩))⟩
    have hinf_map : (H ⊓ TauCeti.dihedralRotations n).map φ.toMonoidHom =
        H.map φ.toMonoidHom ⊓ TauCeti.dihedralRotations n := by
      ext g
      simp only [Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom]
      exact ⟨fun ⟨x, ⟨hxH, hxR⟩, h⟩ ↦ h ▸ ⟨⟨x, hxH, rfl⟩,
          (mem_rotations_map_iff (by omega) (by omega) φ x).mpr hxR⟩,
        fun ⟨⟨x, hxH, h⟩, hφR⟩ ↦
          ⟨x, ⟨hxH, (mem_rotations_map_iff (by omega) (by omega) φ x).mp (h ▸ hφR)⟩, h⟩⟩
    ext
    · dsimp only [toDivBool, rotCard]
      rw [← hinf_map]
      exact Nat.card_congr (φ.subgroupMap (H ⊓ TauCeti.dihedralRotations n)).toEquiv
    · simp only [toDivBool, decide_eq_decide, not_iff_not]; exact hle_iff
  let toFun : AutCl (DihedralGroup n) → Order.DivisorLattice n × Bool :=
    Quotient.lift toDivBool hcongr
  let invFun : Order.DivisorLattice n × Bool → AutCl (DihedralGroup n) := fun p ↦
    if p.2 then AutCl.mk (DihedralGroup.dihedralSubgroup n p.1.1 0)
    else AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / p.1.1 : ℕ) : ZMod n)))
  have hleft : Function.LeftInverse invFun toFun := by
    intro x; induction x using Quotient.inductionOn with
    | h H =>
      change invFun (toDivBool H) = AutCl.mk H
      by_cases hH : H ≤ TauCeti.dihedralRotations n
      · simp only [invFun, toDivBool, hH, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, rotCard, inf_of_le_left hH]
        obtain ⟨_, hHeq⟩ := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations (by omega) hH
        rw [← hHeq]
      · simp only [invFun, toDivBool, hH, not_false_eq_true, decide_true, ↓reduceIte]
        obtain ⟨_, j, _, hHeq⟩ := DihedralGroup.subgroup_closure_r_sr (by omega) hH
        rw [← DihedralGroup.dihedralSubgroup_def] at hHeq
        apply Quotient.sound
        have h0 := autRel_symm (autRel_dihedralSubgroup_zero n (toDivBool H).1.1 j)
        rwa [← hHeq] at h0
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨d, _ | _⟩
    · simp only [invFun, Bool.false_eq_true, ↓reduceIte]
      change toDivBool (Subgroup.zpowers (DihedralGroup.r ((n / d.1 : ℕ) : ZMod n))) = (d, false)
      have hleR : Subgroup.zpowers (DihedralGroup.r ((n / d.1 : ℕ) : ZMod n)) ≤
          TauCeti.dihedralRotations n := Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)
      ext
      · dsimp only [toDivBool, rotCard]; rw [inf_of_le_left hleR]
        exact natCard_zpowers_r_div (by omega) d.dvd_self
      · simp [toDivBool, hleR]
    · simp only [invFun, ↓reduceIte]
      change toDivBool (DihedralGroup.dihedralSubgroup n d.1 0) = (d, true)
      have hnleR := DihedralGroup.dihedralSubgroup_not_le_rotations n d.1 0
      ext
      · dsimp only [toDivBool, rotCard]
        exact DihedralGroup.natCard_dihedralSubgroup_inf_rotations (by omega) d.dvd_self 0
      · simp [toDivBool, hnleR]
  have hinv_le : ∀ p q : Order.DivisorLattice n × Bool, invFun p ≤ invFun q ↔ p ≤ q := by
    rintro ⟨d₁, _ | _⟩ ⟨d₂, _ | _⟩
    · simp [invFun, autCl_type1_le_type1_iff hn d₁.dvd_self d₂.dvd_self]
    · simp [invFun, autCl_type1_le_type2_iff hn d₁.dvd_self d₂.dvd_self 0]
    · simp [invFun, not_autCl_type2_le_type1 hn 0]
    · simp [invFun, autCl_type2_le_type2_iff hn d₁.dvd_self d₂.dvd_self 0 0]
  exact
    { toEquiv := ⟨toFun, invFun, hleft, hright⟩
      map_rel_iff' := by
        intro x y
        calc toFun x ≤ toFun y ↔ invFun (toFun x) ≤ invFun (toFun y) :=
              (hinv_le (toFun x) (toFun y)).symm
          _ ↔ x ≤ y := by rw [hleft x, hleft y] }

end OrderIsoDihedral

end Papers.arxiv_2511_00433

end
