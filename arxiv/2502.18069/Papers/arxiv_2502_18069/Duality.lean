module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.Codes
import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Duality of Linear Codes over $H_{23}$ and $H_{32}$

This module formalizes Sections 4 and 4.1 (`\label{sec:duality}`, Theorems 4.1–4.2, 4.4–4.5, 4.7,
Corollaries 4.3 and 4.6, and Proposition 4.8 `\label{QSDnotSD}`) of Altaf Alshuhail, Rowena Alma
Betty, and Lucky Galvez, *Duality of Codes over Non-unital Rings of Order Six*
(`arXiv:2502.18069v1`).

Using the canonical decomposition $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ from
`Papers.arxiv_2502_18069.Codes`, we formalize the minimum Hamming distance formula, the dual code
$\mathcal{C}^\perp$ with respect to the standard inner product on $H_z^n$, and the characterizations
of nice, self-orthogonal, self-dual, and quasi self-dual (QSD) codes over $H_{23}$ and $H_{32}$,
together with length divisibility conditions and the disjointness of QSD and self-dual codes for
positive lengths.

## Main declarations

* `Papers.arxiv_2502_18069.H23Code.dual`, `Papers.arxiv_2502_18069.H32Code.dual`,
  `IsSelfOrthogonal`, `IsSelfDual`, `IsNice`, `IsQSD`, `minDist`: dual code, duality predicates,
  and minimum Hamming distance for linear codes over $H_{23}$ and $H_{32}$.
* `Papers.arxiv_2502_18069.H23Code.minDist_eq_min`,
  `Papers.arxiv_2502_18069.H32Code.minDist_eq_min`: minimum Hamming distance formula
  $d(\mathcal{C}) = \min\{d(\mathcal{C}_a), d(\mathcal{C}_b)\}$.
* `Papers.arxiv_2502_18069.H23Code.dual_eq_fromParts`,
  `Papers.arxiv_2502_18069.H32Code.dual_eq_fromParts`,
  `Papers.arxiv_2502_18069.H23Code.dual_dual_eq_self_iff`,
  `Papers.arxiv_2502_18069.H32Code.dual_dual_eq_self_iff`: explicit component decomposition of
  $\mathcal{C}^\perp$ and double-dual criterion $(\mathcal{C}^\perp)^\perp = \mathcal{C}$.
* `Papers.arxiv_2502_18069.H23Code.isNice_iff`, `Papers.arxiv_2502_18069.H32Code.isNice_iff`,
  `Papers.arxiv_2502_18069.H23Code.isSelfOrthogonal_iff`,
  `Papers.arxiv_2502_18069.H32Code.isSelfOrthogonal_iff`,
  `Papers.arxiv_2502_18069.H23Code.isQSD_iff`, `Papers.arxiv_2502_18069.H32Code.isQSD_iff`,
  `Papers.arxiv_2502_18069.H23Code.isSelfDual_iff`,
  `Papers.arxiv_2502_18069.H32Code.isSelfDual_iff`: characterizations of nice, self-orthogonal,
  QSD, and self-dual codes over $H_{23}$ and $H_{32}$.
* `Papers.arxiv_2502_18069.H23Code.even_of_isQSD`,
  `Papers.arxiv_2502_18069.H23Code.even_of_isSelfDual`,
  `Papers.arxiv_2502_18069.four_dvd_of_ternary_isSelfDual`,
  `Papers.arxiv_2502_18069.H32Code.four_dvd_of_isQSD`,
  `Papers.arxiv_2502_18069.H32Code.four_dvd_of_isSelfDual`,
  `Papers.arxiv_2502_18069.H23Code.disjoint_qsd_selfDual`,
  `Papers.arxiv_2502_18069.H32Code.disjoint_qsd_selfDual`: length divisibility and disjointness
  of QSD and self-dual codes of positive length $n$.

## Source correspondence

* Section 4:
  * Theorem 4.1: `H23Code.minDist_eq_min`, `H23Code.minDist_fromParts`,
    `H32Code.minDist_eq_min`, `H32Code.minDist_fromParts`.
  * Theorem 4.2: `H23Code.dual_eq_fromParts`, `H23Code.binaryPart_dual`,
    `H23Code.ternaryPart_dual`, `H23Code.dual_dual_eq_self_iff`, `H32Code.dual_eq_fromParts`,
    `H32Code.binaryPart_dual`, `H32Code.ternaryPart_dual`, `H32Code.dual_dual_eq_self_iff`.
  * Corollary 4.3: `H23Code.isNice_iff`, `H32Code.isNice_iff`.
  * Theorem 4.4: `H23Code.isSelfOrthogonal_iff`,
    `H32Code.isSelfOrthogonal_iff`.
  * Theorem 4.5: `H23Code.isSelfOrthogonal_fromParts`,
    `H23Code.isQSD_fromParts`, `H23Code.isQSD_fromParts_of_sq`,
    `H32Code.isSelfOrthogonal_fromParts`, `H32Code.isQSD_fromParts`,
    `H32Code.isQSD_fromParts_of_sq`.
  * Corollary 4.6: `H23Code.isQSD_iff`, `H23Code.isQSD_iff_two_mul_finrank`,
    `H32Code.isQSD_iff`, `H32Code.isQSD_iff_two_mul_finrank`.
  * Theorem 4.7 and length divisibility remarks: `H23Code.isSelfDual_iff`,
    `H32Code.isSelfDual_iff`, `H23Code.even_of_isQSD`, `H23Code.even_of_isSelfDual`,
    `four_dvd_of_ternary_isSelfDual`, `H32Code.four_dvd_of_isQSD`, `H32Code.four_dvd_of_isSelfDual`.
  * Proposition 4.8 (`\label{QSDnotSD}`, for positive length $n$):
    `H23Code.not_isQSD_and_isSelfDual`, `H23Code.disjoint_qsd_selfDual`,
    `H32Code.not_isQSD_and_isSelfDual`, `H32Code.disjoint_qsd_selfDual`.

## Formalization Notes

None (minor typographical slips in the source TeX—writing $\mathbb{F}_p^n$ instead of $H_z^n$ in
the display for $\mathcal{C}^\perp$, writing $a \mathbb{F}_3^n$ for $a \mathbb{F}_2^n$ in the
display of Theorem 4.2(ii), and writing $wt(a\mathbf{y})$ for $wt(b\mathbf{y})$ in the proof of
Theorem 4.1—are silently formalized with their intended mathematical meaning).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2502_18069

/-! ### Duality, self-orthogonality, self-duality, nice, QSD, and minimum distance on `H23Code` -/

namespace H23Code

variable {n : ℕ}

/-- The dual code $\mathcal{C}^\perp = \{y \in H_{23}^n \mid \forall x \in \mathcal{C},\,
x \cdot y = 0\}$ of an $H_{23}$-code $\mathcal{C}$ with respect to the standard inner product. -/
def dual (C : H23Code n) : H23Code n :=
  ofAddSubgroup
    { carrier := {y : Fin n → H23 | ∀ x ∈ C, x ⬝ᵥ y = 0}
      add_mem' := fun {_ _} hy hz x hx ↦ by rw [dotProduct_add, hy x hx, hz x hx, add_zero]
      zero_mem' := fun x _ ↦ dotProduct_zero x
      neg_mem' := fun {_} hy x hx ↦ by rw [dotProduct_neg, hy x hx, neg_zero] }

/-- Membership in $\mathcal{C}^\perp$ means orthogonality to every codeword of $\mathcal{C}$. -/
@[simp, grind =] theorem mem_dual {C : H23Code n} {y : Fin n → H23} :
    y ∈ C.dual ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 := Iff.rfl

/-- Symmetric characterization of membership in $\mathcal{C}^\perp$. -/
theorem mem_dual' {C : H23Code n} {y : Fin n → H23} :
    y ∈ C.dual ↔ ∀ x ∈ C, y ⬝ᵥ x = 0 := by
  rw [mem_dual]; exact ⟨fun h x hx ↦ by rw [dotProduct_comm, h x hx],
    fun h x hx ↦ by rw [dotProduct_comm, h x hx]⟩

/-- An $H_{23}$-code $\mathcal{C}$ is self-orthogonal when
$\mathcal{C} \subseteq \mathcal{C}^\perp$. -/
def IsSelfOrthogonal (C : H23Code n) : Prop := C ≤ C.dual

/-- Unfolding lemma for `H23Code.IsSelfOrthogonal`. -/
@[simp, grind =] theorem isSelfOrthogonal_iff_le {C : H23Code n} :
    C.IsSelfOrthogonal ↔ C ≤ C.dual := Iff.rfl

/-- An $H_{23}$-code $\mathcal{C}$ is self-orthogonal iff any two codewords are orthogonal. -/
theorem isSelfOrthogonal_iff_forall {C : H23Code n} :
    C.IsSelfOrthogonal ↔ ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 :=
  ⟨fun h x hx _ hy ↦ mem_dual.mp (h hy) x hx,
    fun h _ hy ↦ mem_dual.mpr fun x hx ↦ h x hx _ hy⟩

/-- An $H_{23}$-code $\mathcal{C}$ is self-dual when $\mathcal{C} = \mathcal{C}^\perp$. -/
def IsSelfDual (C : H23Code n) : Prop := C = C.dual

/-- Unfolding lemma for `H23Code.IsSelfDual`. -/
@[simp, grind =] theorem isSelfDual_def {C : H23Code n} : C.IsSelfDual ↔ C = C.dual := Iff.rfl

/-- Every self-dual $H_{23}$-code is self-orthogonal. -/
theorem IsSelfDual.isSelfOrthogonal {C : H23Code n} (hC : C.IsSelfDual) :
    C.IsSelfOrthogonal := hC.le

/-- An $H_{23}$-code $\mathcal{C}$ of length $n$ is *nice* when
$|\mathcal{C}| \cdot |\mathcal{C}^\perp| = 6^n$. -/
def IsNice (C : H23Code n) : Prop := Nat.card C * Nat.card C.dual = 6 ^ n

/-- Unfolding lemma for `H23Code.IsNice`. -/
@[simp, grind =] theorem isNice_def {C : H23Code n} :
    C.IsNice ↔ Nat.card C * Nat.card C.dual = 6 ^ n := Iff.rfl

/-- An $H_{23}$-code $\mathcal{C}$ of length $n$ is *quasi self-dual* (*QSD*) when it is
self-orthogonal, $n$ is even, and $|\mathcal{C}| = 6^{n/2}$. -/
def IsQSD (C : H23Code n) : Prop := C.IsSelfOrthogonal ∧ Even n ∧ Nat.card C = 6 ^ (n / 2)

/-- Unfolding lemma for `H23Code.IsQSD`. -/
theorem isQSD_def {C : H23Code n} :
    C.IsQSD ↔ C.IsSelfOrthogonal ∧ Even n ∧ Nat.card C = 6 ^ (n / 2) := Iff.rfl

/-- Equivalent formulation of `H23Code.IsQSD`: $\mathcal{C}$ is QSD iff $\mathcal{C}$ is
self-orthogonal and $|\mathcal{C}|^2 = 6^n$. -/
theorem isQSD_iff_sq (C : H23Code n) :
    C.IsQSD ↔ C.IsSelfOrthogonal ∧ Nat.card C ^ 2 = 6 ^ n := by
  rw [isQSD_def]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨k, rfl⟩, hcard⟩
    rw [hcard, ← pow_mul, show k + k = 2 * k by omega,
      Nat.mul_div_cancel_left k (by decide : 0 < 2), Nat.mul_comm]
  · intro hsq
    rw [natCard_eq_pow_finrank, mul_pow, ← pow_mul, ← pow_mul,
      six_pow_eq_two_pow_mul_three_pow, two_pow_mul_three_pow_inj] at hsq
    obtain ⟨ha, hb⟩ := hsq
    refine ⟨⟨Module.finrank (ZMod 2) C.binaryPart, by omega⟩, ?_⟩
    rw [natCard_eq_pow_finrank, six_pow_eq_two_pow_mul_three_pow]; congr 2 <;> omega

/-- The minimum Hamming distance of an $H_{23}$-code $\mathcal{C}$. -/
noncomputable def minDist (C : H23Code n) : ℕ := Set.hammingMinDist (C : Set (Fin n → H23))

/-- Unfolding lemma for `H23Code.minDist`. -/
theorem minDist_def (C : H23Code n) : C.minDist = Set.hammingMinDist (C : Set (Fin n → H23)) := rfl

/-! ### Sections 4 and 4.1 Theorems for $H_{23}$-codes -/

/-- Minimum Hamming distance of an $H_{23}$-code
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ with nonzero binary and ternary parts:
$d(\mathcal{C}) = \min\{d(\mathcal{C}_a),\, d(\mathcal{C}_b)\}$. -/
theorem minDist_eq_min (C : H23Code n) (ha : C.binaryPart ≠ ⊥) (hb : C.ternaryPart ≠ ⊥) :
    C.minDist =
      min (Set.hammingMinDist (C.binaryPart : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (C.ternaryPart : Set (Fin n → ZMod 3))) := by
  have ha' : C.binaryPart.toAddSubgroup ≠ ⊥ := fun h ↦
    ha (SetLike.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
  have hb' : C.ternaryPart.toAddSubgroup ≠ ⊥ := fun h ↦
    hb (SetLike.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
  obtain ⟨x, hx, hx0, hnormx⟩ := Set.exists_hammingNorm_eq_hammingMinDist ha'
  have hC : C.toAddSubgroup ≠ ⊥ := by
    intro hbot; apply hx0
    have hmem : (fun i ↦ H23.ofF2 (x i)) ∈ C.toAddSubgroup := hx
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact funext fun i ↦ H23.ofF2_eq_zero_iff.mp (congrFun hmem i)
  refine le_antisymm (le_min ?_ ?_) ?_
  · have hu : (fun i ↦ H23.ofF2 (x i)) ∈ (C : Set (Fin n → H23)) := hx
    have hu0 : (fun i ↦ H23.ofF2 (x i)) ≠ 0 := fun h0 ↦
      hx0 (funext fun i ↦ H23.ofF2_eq_zero_iff.mp (congrFun h0 i))
    simpa [minDist_def, H23.hammingNorm_ofF2, hnormx] using
      Set.hammingMinDist_le_hammingNorm C.zero_mem hu hu0
  · obtain ⟨y, hy, hy0, hnormy⟩ := Set.exists_hammingNorm_eq_hammingMinDist hb'
    have hv : (fun i ↦ H23.ofF3 (y i)) ∈ (C : Set (Fin n → H23)) := hy
    have hv0 : (fun i ↦ H23.ofF3 (y i)) ≠ 0 := fun h0 ↦
      hy0 (funext fun i ↦ H23.ofF3_eq_zero_iff.mp (congrFun h0 i))
    simpa [minDist_def, H23.hammingNorm_ofF3, hnormy] using
      Set.hammingMinDist_le_hammingNorm C.zero_mem hv hv0
  · rw [minDist_def, ← coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC]
    intro u hu hu0
    by_cases hxa : (fun i ↦ (u i).aPart) = 0
    · have hxb : (fun i ↦ (u i).bPart) ≠ 0 := fun hxb ↦
        hu0 (funext fun i ↦ H23.ext (congrFun hxa i) (congrFun hxb i))
      exact (min_le_right _ _).trans ((Set.hammingMinDist_le_hammingNorm C.ternaryPart.zero_mem
        (bPart_mem_ternaryPart hu) hxb).trans (H23.hammingNorm_bPart_le u))
    · exact (min_le_left _ _).trans ((Set.hammingMinDist_le_hammingNorm C.binaryPart.zero_mem
        (aPart_mem_binaryPart hu) hxa).trans (H23.hammingNorm_aPart_le u))

/-- Minimum Hamming distance of `fromParts Ca Cb` when `Ca ≠ ⊥` and `Cb ≠ ⊥`. -/
theorem minDist_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n)
    (ha : Ca ≠ ⊥) (hb : Cb ≠ ⊥) :
    (fromParts Ca Cb).minDist =
      min (Set.hammingMinDist (Ca : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (Cb : Set (Fin n → ZMod 3))) := by
  simpa using minDist_eq_min (fromParts Ca Cb) (by simpa using ha) (by simpa using hb)

/-- Explicit direct-sum decomposition of the dual of an $H_{23}$-code:
$$\mathcal{C}^\perp = a \mathcal{C}_a^\perp \oplus b \mathbb{F}_3^n.$$ -/
theorem dual_eq_fromParts (C : H23Code n) :
    C.dual = fromParts (Submodule.euclideanDual C.binaryPart) ⊤ := by
  ext u; rw [mem_dual, mem_fromParts_iff, Submodule.mem_euclideanDual]
  simp only [Submodule.mem_top, and_true]
  refine ⟨fun h x hx ↦ ?_, fun h v hv ↦ ?_⟩
  · have h0 := h (fun i ↦ H23.ofF2 (x i)) hx
    rw [H23.dotProduct_eq] at h0; exact H23.ofF2_eq_zero_iff.mp h0
  · rw [H23.dotProduct_eq, H23.ofF2_eq_zero_iff]
    exact h (fun i ↦ (v i).aPart) (aPart_mem_binaryPart hv)

/-- The binary part of the dual of an $H_{23}$-code $\mathcal{C}$ is $\mathcal{C}_a^\perp$. -/
@[simp] theorem binaryPart_dual (C : H23Code n) :
    C.dual.binaryPart = Submodule.euclideanDual C.binaryPart := by
  rw [dual_eq_fromParts, binaryPart_fromParts]

/-- The ternary part of the dual of an $H_{23}$-code $\mathcal{C}$ is $\mathbb{F}_3^n$. -/
@[simp] theorem ternaryPart_dual (C : H23Code n) : C.dual.ternaryPart = ⊤ := by
  rw [dual_eq_fromParts, ternaryPart_fromParts]

/-- The double dual of an $H_{23}$-code $\mathcal{C}$ is
$(\mathcal{C}^\perp)^\perp = a \mathcal{C}_a \oplus b \mathbb{F}_3^n$. -/
theorem dual_dual_eq_fromParts (C : H23Code n) : C.dual.dual = fromParts C.binaryPart ⊤ := by
  rw [dual_eq_fromParts C.dual, binaryPart_dual, Submodule.euclideanDual_euclideanDual]

/-- For an $H_{23}$-code $\mathcal{C}$, $(\mathcal{C}^\perp)^\perp = \mathcal{C}$ holds if and only
if $\mathcal{C}_b = \mathbb{F}_3^n$. -/
theorem dual_dual_eq_self_iff (C : H23Code n) : C.dual.dual = C ↔ C.ternaryPart = ⊤ := by
  rw [dual_dual_eq_fromParts]; nth_rw 2 [← fromParts_binaryPart_ternaryPart C]
  rw [fromParts_inj]; simp [eq_comm]

/-- Cardinality of the dual of an $H_{23}$-code $\mathcal{C}$ of length $n$:
$|\mathcal{C}^\perp| = 2^{n - \dim_{\mathbb{F}_2}(\mathcal{C}_a)} \cdot 3^n$. -/
theorem natCard_dual (C : H23Code n) :
    Nat.card C.dual = 2 ^ (n - Module.finrank (ZMod 2) C.binaryPart) * 3 ^ n := by
  rw [natCard_eq_pow_finrank, binaryPart_dual, ternaryPart_dual]
  have h1 := Submodule.finrank_add_finrank_euclideanDual C.binaryPart
  have h2 : Module.finrank (ZMod 3) (⊤ : TernaryCode n) = n := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [Fintype.card_fin] at h1
  rw [h2, show Module.finrank (ZMod 2) (Submodule.euclideanDual C.binaryPart) =
    n - Module.finrank (ZMod 2) C.binaryPart by omega]

/-- Product of the cardinalities of an $H_{23}$-code and its dual:
$|\mathcal{C}| \cdot |\mathcal{C}^\perp| = 2^n \cdot 3^{n + \dim_{\mathbb{F}_3}(\mathcal{C}_b)}$. -/
theorem natCard_mul_natCard_dual (C : H23Code n) :
    Nat.card C * Nat.card C.dual =
      2 ^ n * 3 ^ (n + Module.finrank (ZMod 3) C.ternaryPart) := by
  rw [natCard_eq_pow_finrank, natCard_dual]
  have hle : Module.finrank (ZMod 2) C.binaryPart ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le C.binaryPart
  rw [show (2 ^ Module.finrank (ZMod 2) C.binaryPart *
      3 ^ Module.finrank (ZMod 3) C.ternaryPart) *
      (2 ^ (n - Module.finrank (ZMod 2) C.binaryPart) * 3 ^ n) =
      (2 ^ Module.finrank (ZMod 2) C.binaryPart *
        2 ^ (n - Module.finrank (ZMod 2) C.binaryPart)) *
      (3 ^ n * 3 ^ Module.finrank (ZMod 3) C.ternaryPart) by ring,
    ← pow_add, ← pow_add, Nat.add_sub_of_le hle]

/-- An $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is nice
($|\mathcal{C}||\mathcal{C}^\perp| = 6^n$) if and only if $\mathcal{C}_b = \{\mathbf{0}\}$. -/
theorem isNice_iff (C : H23Code n) : C.IsNice ↔ C.ternaryPart = ⊥ := by
  rw [isNice_def, natCard_mul_natCard_dual, six_pow_eq_two_pow_mul_three_pow,
    two_pow_mul_three_pow_inj]; simp [Submodule.finrank_eq_zero]

/-- An $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is self-orthogonal if
and only if its binary part $\mathcal{C}_a$ is a binary self-orthogonal code. -/
theorem isSelfOrthogonal_iff (C : H23Code n) :
    C.IsSelfOrthogonal ↔ C.binaryPart.IsSelfOrthogonal := by
  rw [isSelfOrthogonal_iff_le, dual_eq_fromParts]; nth_rw 1 [← fromParts_binaryPart_ternaryPart C]
  rw [fromParts_le_fromParts_iff, Submodule.isSelfOrthogonal_iff_le]; exact and_iff_left le_top

/-- If $\mathcal{C}_a$ is a binary self-orthogonal code and $\mathcal{C}_b$ is any ternary linear
code, then $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is self-orthogonal over $H_{23}$.
-/
theorem isSelfOrthogonal_fromParts {Ca : BinaryCode n} (hCa : Ca.IsSelfOrthogonal)
    (Cb : TernaryCode n) : (fromParts Ca Cb).IsSelfOrthogonal := by
  rw [isSelfOrthogonal_iff, binaryPart_fromParts]; exact hCa

/-- If $\mathcal{C}_a$ is binary self-orthogonal of even length $n$ and
$|\mathcal{C}_a||\mathcal{C}_b| = 6^{n/2}$, then $a \mathcal{C}_a \oplus b \mathcal{C}_b$ is QSD. -/
theorem isQSD_fromParts {Ca : BinaryCode n} {Cb : TernaryCode n} (hCa : Ca.IsSelfOrthogonal)
    (hn : Even n) (hcard : Nat.card Ca * Nat.card Cb = 6 ^ (n / 2)) :
    (fromParts Ca Cb).IsQSD := by
  rw [isQSD_def, natCard_fromParts]; exact ⟨isSelfOrthogonal_fromParts hCa Cb, hn, hcard⟩

/-- Equivalent square-cardinality form of `isQSD_fromParts`: if $\mathcal{C}_a$ is binary
self-orthogonal and $(|\mathcal{C}_a||\mathcal{C}_b|)^2 = 6^n$, then
$a \mathcal{C}_a \oplus b \mathcal{C}_b$ is QSD (automatically forcing $n$ even). -/
theorem isQSD_fromParts_of_sq {Ca : BinaryCode n} {Cb : TernaryCode n} (hCa : Ca.IsSelfOrthogonal)
    (hcard : (Nat.card Ca * Nat.card Cb) ^ 2 = 6 ^ n) :
    (fromParts Ca Cb).IsQSD := by
  rw [isQSD_iff_sq, natCard_fromParts]; exact ⟨isSelfOrthogonal_fromParts hCa Cb, hcard⟩

/-- An $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is QSD if
and only if $\mathcal{C}_a$ is binary self-dual and $\dim_{\mathbb{F}_3}(\mathcal{C}_b) = n / 2$. -/
theorem isQSD_iff (C : H23Code n) :
    C.IsQSD ↔ C.binaryPart.IsSelfDual ∧ Module.finrank (ZMod 3) C.ternaryPart = n / 2 := by
  rw [isQSD_def, isSelfOrthogonal_iff, natCard_eq_pow_finrank,
    six_pow_eq_two_pow_mul_three_pow, two_pow_mul_three_pow_inj,
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq, Fintype.card_fin]
  refine ⟨fun ⟨horth, ⟨k, hk⟩, hka, hkb⟩ ↦ ⟨⟨horth, by omega⟩, hkb⟩,
    fun ⟨⟨horth, hka⟩, hkb⟩ ↦ ⟨horth, ⟨Module.finrank (ZMod 2) C.binaryPart, by omega⟩,
      by omega, hkb⟩⟩

/-- Characterization of QSD codes over $H_{23}$ via exact double dimension: $\mathcal{C}$ is QSD if
and only if $\mathcal{C}_a$ is binary self-dual and $2 \dim_{\mathbb{F}_3}(\mathcal{C}_b) = n$. -/
theorem isQSD_iff_two_mul_finrank (C : H23Code n) :
    C.IsQSD ↔ C.binaryPart.IsSelfDual ∧ 2 * Module.finrank (ZMod 3) C.ternaryPart = n := by
  rw [isQSD_iff]; refine and_congr_right fun hCa ↦ ?_
  have h2 : 2 * Module.finrank (ZMod 2) C.binaryPart = n := by
    simpa [Fintype.card_fin] using hCa.two_mul_finrank_eq_card
  omega

/-- An $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is
self-dual if and only if $\mathcal{C}_a$ is binary self-dual and $\mathcal{C}_b = \mathbb{F}_3^n$.
-/
theorem isSelfDual_iff (C : H23Code n) :
    C.IsSelfDual ↔ C.binaryPart.IsSelfDual ∧ C.ternaryPart = ⊤ := by
  rw [isSelfDual_def, dual_eq_fromParts]; nth_rw 1 [← fromParts_binaryPart_ternaryPart C]
  rw [fromParts_inj, Submodule.isSelfDual_iff]

/-- Every QSD $H_{23}$-code has even length. -/
theorem even_of_isQSD {C : H23Code n} (hC : C.IsQSD) : Even n := hC.2.1

/-- Every self-dual $H_{23}$-code has even length. -/
theorem even_of_isSelfDual {C : H23Code n} (hC : C.IsSelfDual) : Even n := by
  have hCa := ((isSelfDual_iff C).mp hC).1
  have h2 : 2 * Module.finrank (ZMod 2) C.binaryPart = n := by
    simpa [Fintype.card_fin] using hCa.two_mul_finrank_eq_card
  exact ⟨Module.finrank (ZMod 2) C.binaryPart, by omega⟩

/-- No $H_{23}$-code of positive length $n$ can be both QSD and self-dual. -/
theorem not_isQSD_and_isSelfDual [NeZero n] (C : H23Code n) : ¬ (C.IsQSD ∧ C.IsSelfDual) := by
  rintro ⟨hQ, hS⟩
  have hkb := ((isQSD_iff_two_mul_finrank C).mp hQ).2
  rw [((isSelfDual_iff C).mp hS).2, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hkb
  exact NeZero.ne n (by omega)

/-- The set of QSD codes of positive length $n$ over $H_{23}$ and the set of self-dual codes of
length $n$ over $H_{23}$ are disjoint: $\mathcal{Q} \cap \mathcal{S} = \emptyset$. -/
theorem disjoint_qsd_selfDual [NeZero n] :
    {C : H23Code n | C.IsQSD} ∩ {C : H23Code n | C.IsSelfDual} = ∅ :=
  Set.ext fun C ↦ ⟨fun ⟨hQ, hS⟩ ↦ not_isQSD_and_isSelfDual C ⟨hQ, hS⟩, False.elim⟩

end H23Code

/-! ### Duality, self-orthogonality, self-duality, nice, QSD, and minimum distance on `H32Code` -/

namespace H32Code

variable {n : ℕ}

/-- The dual code $\mathcal{C}^\perp = \{y \in H_{32}^n \mid \forall x \in \mathcal{C},\,
x \cdot y = 0\}$ of an $H_{32}$-code $\mathcal{C}$ with respect to the standard inner product. -/
def dual (C : H32Code n) : H32Code n :=
  ofAddSubgroup
    { carrier := {y : Fin n → H32 | ∀ x ∈ C, x ⬝ᵥ y = 0}
      add_mem' := fun {_ _} hy hz x hx ↦ by rw [dotProduct_add, hy x hx, hz x hx, add_zero]
      zero_mem' := fun x _ ↦ dotProduct_zero x
      neg_mem' := fun {_} hy x hx ↦ by rw [dotProduct_neg, hy x hx, neg_zero] }

/-- Membership in $\mathcal{C}^\perp$ means orthogonality to every codeword of $\mathcal{C}$. -/
@[simp, grind =] theorem mem_dual {C : H32Code n} {y : Fin n → H32} :
    y ∈ C.dual ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 := Iff.rfl

/-- Symmetric characterization of membership in $\mathcal{C}^\perp$. -/
theorem mem_dual' {C : H32Code n} {y : Fin n → H32} :
    y ∈ C.dual ↔ ∀ x ∈ C, y ⬝ᵥ x = 0 := by
  rw [mem_dual]; exact ⟨fun h x hx ↦ by rw [dotProduct_comm, h x hx],
    fun h x hx ↦ by rw [dotProduct_comm, h x hx]⟩

/-- An $H_{32}$-code $\mathcal{C}$ is self-orthogonal when
$\mathcal{C} \subseteq \mathcal{C}^\perp$. -/
def IsSelfOrthogonal (C : H32Code n) : Prop := C ≤ C.dual

/-- Unfolding lemma for `H32Code.IsSelfOrthogonal`. -/
@[simp, grind =] theorem isSelfOrthogonal_iff_le {C : H32Code n} :
    C.IsSelfOrthogonal ↔ C ≤ C.dual := Iff.rfl

/-- An $H_{32}$-code $\mathcal{C}$ is self-orthogonal iff any two codewords are orthogonal. -/
theorem isSelfOrthogonal_iff_forall {C : H32Code n} :
    C.IsSelfOrthogonal ↔ ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 :=
  ⟨fun h x hx _ hy ↦ mem_dual.mp (h hy) x hx,
    fun h _ hy ↦ mem_dual.mpr fun x hx ↦ h x hx _ hy⟩

/-- An $H_{32}$-code $\mathcal{C}$ is self-dual when $\mathcal{C} = \mathcal{C}^\perp$. -/
def IsSelfDual (C : H32Code n) : Prop := C = C.dual

/-- Unfolding lemma for `H32Code.IsSelfDual`. -/
@[simp, grind =] theorem isSelfDual_def {C : H32Code n} : C.IsSelfDual ↔ C = C.dual := Iff.rfl

/-- Every self-dual $H_{32}$-code is self-orthogonal. -/
theorem IsSelfDual.isSelfOrthogonal {C : H32Code n} (hC : C.IsSelfDual) :
    C.IsSelfOrthogonal := hC.le

/-- An $H_{32}$-code $\mathcal{C}$ of length $n$ is *nice* when
$|\mathcal{C}| \cdot |\mathcal{C}^\perp| = 6^n$. -/
def IsNice (C : H32Code n) : Prop := Nat.card C * Nat.card C.dual = 6 ^ n

/-- Unfolding lemma for `H32Code.IsNice`. -/
@[simp, grind =] theorem isNice_def {C : H32Code n} :
    C.IsNice ↔ Nat.card C * Nat.card C.dual = 6 ^ n := Iff.rfl

/-- An $H_{32}$-code $\mathcal{C}$ of length $n$ is *quasi self-dual* (*QSD*) when it is
self-orthogonal, $n$ is even, and $|\mathcal{C}| = 6^{n/2}$. -/
def IsQSD (C : H32Code n) : Prop := C.IsSelfOrthogonal ∧ Even n ∧ Nat.card C = 6 ^ (n / 2)

/-- Unfolding lemma for `H32Code.IsQSD`. -/
theorem isQSD_def {C : H32Code n} :
    C.IsQSD ↔ C.IsSelfOrthogonal ∧ Even n ∧ Nat.card C = 6 ^ (n / 2) := Iff.rfl

/-- Equivalent formulation of `H32Code.IsQSD`: $\mathcal{C}$ is QSD iff $\mathcal{C}$ is
self-orthogonal and $|\mathcal{C}|^2 = 6^n$. -/
theorem isQSD_iff_sq (C : H32Code n) :
    C.IsQSD ↔ C.IsSelfOrthogonal ∧ Nat.card C ^ 2 = 6 ^ n := by
  rw [isQSD_def]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨k, rfl⟩, hcard⟩
    rw [hcard, ← pow_mul, show k + k = 2 * k by omega,
      Nat.mul_div_cancel_left k (by decide : 0 < 2), Nat.mul_comm]
  · intro hsq
    rw [natCard_eq_pow_finrank, mul_pow, ← pow_mul, ← pow_mul,
      six_pow_eq_two_pow_mul_three_pow, two_pow_mul_three_pow_inj] at hsq
    obtain ⟨ha, hb⟩ := hsq
    refine ⟨⟨Module.finrank (ZMod 2) C.binaryPart, by omega⟩, ?_⟩
    rw [natCard_eq_pow_finrank, six_pow_eq_two_pow_mul_three_pow]; congr 2 <;> omega

/-- The minimum Hamming distance of an $H_{32}$-code $\mathcal{C}$. -/
noncomputable def minDist (C : H32Code n) : ℕ := Set.hammingMinDist (C : Set (Fin n → H32))

/-- Unfolding lemma for `H32Code.minDist`. -/
theorem minDist_def (C : H32Code n) : C.minDist = Set.hammingMinDist (C : Set (Fin n → H32)) := rfl

/-! ### Sections 4 and 4.1 Theorems for $H_{32}$-codes -/

/-- Minimum Hamming distance of an $H_{32}$-code
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ with nonzero binary and ternary parts:
$d(\mathcal{C}) = \min\{d(\mathcal{C}_a),\, d(\mathcal{C}_b)\}$. -/
theorem minDist_eq_min (C : H32Code n) (ha : C.binaryPart ≠ ⊥) (hb : C.ternaryPart ≠ ⊥) :
    C.minDist =
      min (Set.hammingMinDist (C.binaryPart : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (C.ternaryPart : Set (Fin n → ZMod 3))) := by
  have ha' : C.binaryPart.toAddSubgroup ≠ ⊥ := fun h ↦
    ha (SetLike.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
  have hb' : C.ternaryPart.toAddSubgroup ≠ ⊥ := fun h ↦
    hb (SetLike.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
  obtain ⟨x, hx, hx0, hnormx⟩ := Set.exists_hammingNorm_eq_hammingMinDist ha'
  have hC : C.toAddSubgroup ≠ ⊥ := by
    intro hbot; apply hx0
    have hmem : (fun i ↦ H32.ofF2 (x i)) ∈ C.toAddSubgroup := hx
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact funext fun i ↦ H32.ofF2_eq_zero_iff.mp (congrFun hmem i)
  refine le_antisymm (le_min ?_ ?_) ?_
  · have hu : (fun i ↦ H32.ofF2 (x i)) ∈ (C : Set (Fin n → H32)) := hx
    have hu0 : (fun i ↦ H32.ofF2 (x i)) ≠ 0 := fun h0 ↦
      hx0 (funext fun i ↦ H32.ofF2_eq_zero_iff.mp (congrFun h0 i))
    simpa [minDist_def, H32.hammingNorm_ofF2, hnormx] using
      Set.hammingMinDist_le_hammingNorm C.zero_mem hu hu0
  · obtain ⟨y, hy, hy0, hnormy⟩ := Set.exists_hammingNorm_eq_hammingMinDist hb'
    have hv : (fun i ↦ H32.ofF3 (y i)) ∈ (C : Set (Fin n → H32)) := hy
    have hv0 : (fun i ↦ H32.ofF3 (y i)) ≠ 0 := fun h0 ↦
      hy0 (funext fun i ↦ H32.ofF3_eq_zero_iff.mp (congrFun h0 i))
    simpa [minDist_def, H32.hammingNorm_ofF3, hnormy] using
      Set.hammingMinDist_le_hammingNorm C.zero_mem hv hv0
  · rw [minDist_def, ← coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC]
    intro u hu hu0
    by_cases hxa : (fun i ↦ (u i).aPart) = 0
    · have hxb : (fun i ↦ (u i).bPart) ≠ 0 := fun hxb ↦
        hu0 (funext fun i ↦ H32.ext (congrFun hxa i) (congrFun hxb i))
      exact (min_le_right _ _).trans ((Set.hammingMinDist_le_hammingNorm C.ternaryPart.zero_mem
        (bPart_mem_ternaryPart hu) hxb).trans (H32.hammingNorm_bPart_le u))
    · exact (min_le_left _ _).trans ((Set.hammingMinDist_le_hammingNorm C.binaryPart.zero_mem
        (aPart_mem_binaryPart hu) hxa).trans (H32.hammingNorm_aPart_le u))

/-- Minimum Hamming distance of `fromParts Ca Cb` when `Ca ≠ ⊥` and `Cb ≠ ⊥`. -/
theorem minDist_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n)
    (ha : Ca ≠ ⊥) (hb : Cb ≠ ⊥) :
    (fromParts Ca Cb).minDist =
      min (Set.hammingMinDist (Ca : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (Cb : Set (Fin n → ZMod 3))) := by
  simpa using minDist_eq_min (fromParts Ca Cb) (by simpa using ha) (by simpa using hb)

/-- Explicit direct-sum decomposition of the dual of an $H_{32}$-code:
$$\mathcal{C}^\perp = a \mathbb{F}_2^n \oplus b \mathcal{C}_b^\perp.$$ -/
theorem dual_eq_fromParts (C : H32Code n) :
    C.dual = fromParts ⊤ (Submodule.euclideanDual C.ternaryPart) := by
  ext u; rw [mem_dual, mem_fromParts_iff, Submodule.mem_euclideanDual]
  simp only [Submodule.mem_top, true_and]
  refine ⟨fun h y hy ↦ ?_, fun h v hv ↦ ?_⟩
  · have h0 := h (fun i ↦ H32.ofF3 (y i)) hy
    rw [H32.dotProduct_eq] at h0; exact H32.ofF3_eq_zero_iff.mp h0
  · rw [H32.dotProduct_eq, H32.ofF3_eq_zero_iff]
    exact h (fun i ↦ (v i).bPart) (bPart_mem_ternaryPart hv)

/-- The binary part of the dual of an $H_{32}$-code $\mathcal{C}$ is $\mathbb{F}_2^n$. -/
@[simp] theorem binaryPart_dual (C : H32Code n) : C.dual.binaryPart = ⊤ := by
  rw [dual_eq_fromParts, binaryPart_fromParts]

/-- The ternary part of the dual of an $H_{32}$-code $\mathcal{C}$ is $\mathcal{C}_b^\perp$. -/
@[simp] theorem ternaryPart_dual (C : H32Code n) :
    C.dual.ternaryPart = Submodule.euclideanDual C.ternaryPart := by
  rw [dual_eq_fromParts, ternaryPart_fromParts]

/-- The double dual of an $H_{32}$-code $\mathcal{C}$ is
$(\mathcal{C}^\perp)^\perp = a \mathbb{F}_2^n \oplus b \mathcal{C}_b$. -/
theorem dual_dual_eq_fromParts (C : H32Code n) : C.dual.dual = fromParts ⊤ C.ternaryPart := by
  rw [dual_eq_fromParts C.dual, ternaryPart_dual, Submodule.euclideanDual_euclideanDual]

/-- For an $H_{32}$-code $\mathcal{C}$, $(\mathcal{C}^\perp)^\perp = \mathcal{C}$ holds if and only
if $\mathcal{C}_a = \mathbb{F}_2^n$. -/
theorem dual_dual_eq_self_iff (C : H32Code n) : C.dual.dual = C ↔ C.binaryPart = ⊤ := by
  rw [dual_dual_eq_fromParts]; nth_rw 2 [← fromParts_binaryPart_ternaryPart C]
  rw [fromParts_inj]; simp [eq_comm]

/-- Cardinality of the dual of an $H_{32}$-code $\mathcal{C}$ of length $n$:
$|\mathcal{C}^\perp| = 2^n \cdot 3^{n - \dim_{\mathbb{F}_3}(\mathcal{C}_b)}$. -/
theorem natCard_dual (C : H32Code n) :
    Nat.card C.dual = 2 ^ n * 3 ^ (n - Module.finrank (ZMod 3) C.ternaryPart) := by
  rw [natCard_eq_pow_finrank, binaryPart_dual, ternaryPart_dual]
  have h1 : Module.finrank (ZMod 2) (⊤ : BinaryCode n) = n := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h2 := Submodule.finrank_add_finrank_euclideanDual C.ternaryPart
  rw [Fintype.card_fin] at h2
  rw [h1, show Module.finrank (ZMod 3) (Submodule.euclideanDual C.ternaryPart) =
    n - Module.finrank (ZMod 3) C.ternaryPart by omega]

/-- Product of the cardinalities of an $H_{32}$-code and its dual:
$|\mathcal{C}| \cdot |\mathcal{C}^\perp| = 2^{n + \dim_{\mathbb{F}_2}(\mathcal{C}_a)} \cdot 3^n$. -/
theorem natCard_mul_natCard_dual (C : H32Code n) :
    Nat.card C * Nat.card C.dual =
      2 ^ (n + Module.finrank (ZMod 2) C.binaryPart) * 3 ^ n := by
  rw [natCard_eq_pow_finrank, natCard_dual]
  have hle : Module.finrank (ZMod 3) C.ternaryPart ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le C.ternaryPart
  rw [show (2 ^ Module.finrank (ZMod 2) C.binaryPart *
      3 ^ Module.finrank (ZMod 3) C.ternaryPart) *
      (2 ^ n * 3 ^ (n - Module.finrank (ZMod 3) C.ternaryPart)) =
      (2 ^ n * 2 ^ Module.finrank (ZMod 2) C.binaryPart) *
      (3 ^ Module.finrank (ZMod 3) C.ternaryPart *
        3 ^ (n - Module.finrank (ZMod 3) C.ternaryPart)) by ring,
    ← pow_add, ← pow_add, Nat.add_sub_of_le hle]

/-- An $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is nice
($|\mathcal{C}||\mathcal{C}^\perp| = 6^n$) if and only if $\mathcal{C}_a = \{\mathbf{0}\}$. -/
theorem isNice_iff (C : H32Code n) : C.IsNice ↔ C.binaryPart = ⊥ := by
  rw [isNice_def, natCard_mul_natCard_dual, six_pow_eq_two_pow_mul_three_pow,
    two_pow_mul_three_pow_inj]; simp [Submodule.finrank_eq_zero]

/-- An $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is self-orthogonal if
and only if its ternary part $\mathcal{C}_b$ is a ternary self-orthogonal code. -/
theorem isSelfOrthogonal_iff (C : H32Code n) :
    C.IsSelfOrthogonal ↔ C.ternaryPart.IsSelfOrthogonal := by
  rw [isSelfOrthogonal_iff_le, dual_eq_fromParts]; nth_rw 1 [← fromParts_binaryPart_ternaryPart C]
  rw [fromParts_le_fromParts_iff, Submodule.isSelfOrthogonal_iff_le]; exact and_iff_right le_top

/-- If $\mathcal{C}_a$ is any binary linear code and $\mathcal{C}_b$ is a ternary self-orthogonal
code, then $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is self-orthogonal over $H_{32}$.
-/
theorem isSelfOrthogonal_fromParts (Ca : BinaryCode n) {Cb : TernaryCode n}
    (hCb : Cb.IsSelfOrthogonal) : (fromParts Ca Cb).IsSelfOrthogonal := by
  rw [isSelfOrthogonal_iff, ternaryPart_fromParts]; exact hCb

/-- If $\mathcal{C}_b$ is ternary self-orthogonal of even length $n$ and
$|\mathcal{C}_a||\mathcal{C}_b| = 6^{n/2}$, then $a \mathcal{C}_a \oplus b \mathcal{C}_b$ is QSD. -/
theorem isQSD_fromParts {Ca : BinaryCode n} {Cb : TernaryCode n} (hCb : Cb.IsSelfOrthogonal)
    (hn : Even n) (hcard : Nat.card Ca * Nat.card Cb = 6 ^ (n / 2)) :
    (fromParts Ca Cb).IsQSD := by
  rw [isQSD_def, natCard_fromParts]; exact ⟨isSelfOrthogonal_fromParts Ca hCb, hn, hcard⟩

/-- Equivalent square-cardinality form of `isQSD_fromParts`: if $\mathcal{C}_b$ is ternary
self-orthogonal and $(|\mathcal{C}_a||\mathcal{C}_b|)^2 = 6^n$, then
$a \mathcal{C}_a \oplus b \mathcal{C}_b$ is QSD (automatically forcing $n$ even). -/
theorem isQSD_fromParts_of_sq {Ca : BinaryCode n} {Cb : TernaryCode n} (hCb : Cb.IsSelfOrthogonal)
    (hcard : (Nat.card Ca * Nat.card Cb) ^ 2 = 6 ^ n) :
    (fromParts Ca Cb).IsQSD := by
  rw [isQSD_iff_sq, natCard_fromParts]; exact ⟨isSelfOrthogonal_fromParts Ca hCb, hcard⟩

/-- An $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is QSD if
and only if $\dim_{\mathbb{F}_2}(\mathcal{C}_a) = n / 2$ and $\mathcal{C}_b$ is ternary self-dual.
-/
theorem isQSD_iff (C : H32Code n) :
    C.IsQSD ↔ Module.finrank (ZMod 2) C.binaryPart = n / 2 ∧ C.ternaryPart.IsSelfDual := by
  rw [isQSD_def, isSelfOrthogonal_iff, natCard_eq_pow_finrank,
    six_pow_eq_two_pow_mul_three_pow, two_pow_mul_three_pow_inj,
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq, Fintype.card_fin]
  refine ⟨fun ⟨horth, ⟨k, hk⟩, hka, hkb⟩ ↦ ⟨hka, horth, by omega⟩,
    fun ⟨hka, horth, hkb⟩ ↦ ⟨horth, ⟨Module.finrank (ZMod 3) C.ternaryPart, by omega⟩,
      hka, by omega⟩⟩

/-- Characterization of QSD codes over $H_{32}$ via exact double dimension: $\mathcal{C}$ is QSD if
and only if $2 \dim_{\mathbb{F}_2}(\mathcal{C}_a) = n$ and $\mathcal{C}_b$ is ternary self-dual. -/
theorem isQSD_iff_two_mul_finrank (C : H32Code n) :
    C.IsQSD ↔ 2 * Module.finrank (ZMod 2) C.binaryPart = n ∧ C.ternaryPart.IsSelfDual := by
  rw [isQSD_iff, and_comm]
  refine (and_congr_right fun hCb ↦ ?_).trans and_comm
  have h2 : 2 * Module.finrank (ZMod 3) C.ternaryPart = n := by
    simpa [Fintype.card_fin] using hCb.two_mul_finrank_eq_card
  omega

/-- An $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is
self-dual if and only if $\mathcal{C}_a = \mathbb{F}_2^n$ and $\mathcal{C}_b$ is ternary self-dual.
-/
theorem isSelfDual_iff (C : H32Code n) :
    C.IsSelfDual ↔ C.binaryPart = ⊤ ∧ C.ternaryPart.IsSelfDual := by
  rw [isSelfDual_def, dual_eq_fromParts]; nth_rw 1 [← fromParts_binaryPart_ternaryPart C]
  rw [fromParts_inj, Submodule.isSelfDual_iff]

/-- No $H_{32}$-code of positive length $n$ can be both QSD and self-dual. -/
theorem not_isQSD_and_isSelfDual [NeZero n] (C : H32Code n) : ¬ (C.IsQSD ∧ C.IsSelfDual) := by
  rintro ⟨hQ, hS⟩
  have hka := ((isQSD_iff_two_mul_finrank C).mp hQ).1
  rw [((isSelfDual_iff C).mp hS).1, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hka
  exact NeZero.ne n (by omega)

/-- The set of QSD codes of positive length $n$ over $H_{32}$ and the set of self-dual codes of
length $n$ over $H_{32}$ are disjoint: $\mathcal{Q} \cap \mathcal{S} = \emptyset$. -/
theorem disjoint_qsd_selfDual [NeZero n] :
    {C : H32Code n | C.IsQSD} ∩ {C : H32Code n | C.IsSelfDual} = ∅ :=
  Set.ext fun C ↦ ⟨fun ⟨hQ, hS⟩ ↦ not_isQSD_and_isSelfDual C ⟨hQ, hS⟩, False.elim⟩

end H32Code

/-! ### Divisibility of the length of ternary self-dual and $H_{32}$ QSD/self-dual codes by $4$ -/

/-- No element $x \in \mathbb{F}_3$ satisfies $x^2 = -1$. -/
private theorem zmod_three_mul_self_ne_neg_one (x : ZMod 3) : x * x ≠ -1 := by
  revert x; decide

/-- Every ternary self-dual linear code of length $n$ has length divisible by $4$. -/
theorem four_dvd_of_ternary_isSelfDual {n : ℕ} {Cb : TernaryCode n} (hCb : Cb.IsSelfDual) :
    4 ∣ n := by
  classical
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet Cb
  have hcard_s : Fintype.card s = Module.finrank (ZMod 3) Cb := by
    rw [hs.equiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have h2 : 2 * Fintype.card s = n := by
    rw [hcard_s]; simpa [Fintype.card_fin] using hCb.two_mul_finrank_eq_card
  have hsum : Fintype.card s + Fintype.card ↥(sᶜ) = n := by
    simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (Equiv.Set.sumCompl s)
  have hcard_eq : Fintype.card s = Fintype.card ↥(sᶜ) := by omega
  let e : s ≃ ↥(sᶜ) := Fintype.equivOfCardEq hcard_eq
  let G := hs.generatorMatrix
  have hG_orth : G * Gᵀ = 0 := by
    rw [← Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero,
      hs.generatedBy_generatorMatrix]
    exact hCb.isSelfOrthogonal
  let A : Matrix s ↥(sᶜ) (ZMod 3) := G.submatrix id (Subtype.val : ↥(sᶜ) → Fin n)
  let B : Matrix s s (ZMod 3) := A.submatrix id e
  have hBB : B * Bᵀ = -(1 : Matrix s s (ZMod 3)) := by
    ext r₁ r₂
    have h0 := congrFun (congrFun hG_orth r₁) r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h0
    rw [← (Equiv.Set.sumCompl s).sum_comp] at h0
    have hsum_split :
        (∑ j : s ⊕ ↥(sᶜ), G r₁ (Equiv.Set.sumCompl s j) * G r₂ (Equiv.Set.sumCompl s j)) =
          (1 : Matrix s s (ZMod 3)) r₁ r₂ + (B * Bᵀ) r₁ r₂ := by
      rw [Fintype.sum_sum_type]
      congr 1
      · simp [G, Equiv.Set.sumCompl_apply_inl, Pi.single_apply, Matrix.one_apply, eq_comm]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, B, A, Matrix.submatrix_apply, id_eq,
          Equiv.Set.sumCompl_apply_inr]
        exact (e.sum_comp fun j : ↥(sᶜ) ↦ G r₁ j * G r₂ j).symm
    rw [hsum_split] at h0
    simpa [Matrix.neg_apply] using eq_neg_of_add_eq_zero_right h0
  have hdet := congrArg Matrix.det hBB
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg, Matrix.det_one, mul_one] at hdet
  have heven_s : Even (Fintype.card s) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hdet
    exact zmod_three_mul_self_ne_neg_one B.det hdet
  obtain ⟨m, hm⟩ := heven_s
  exact ⟨m, by omega⟩

namespace H32Code

variable {n : ℕ}

/-- Every QSD $H_{32}$-code has length divisible by $4$. -/
theorem four_dvd_of_isQSD {C : H32Code n} (hC : C.IsQSD) : 4 ∣ n :=
  four_dvd_of_ternary_isSelfDual ((isQSD_iff C).mp hC).2

/-- Every self-dual $H_{32}$-code has length divisible by $4$. -/
theorem four_dvd_of_isSelfDual {C : H32Code n} (hC : C.IsSelfDual) : 4 ∣ n :=
  four_dvd_of_ternary_isSelfDual ((isSelfDual_iff C).mp hC).2

end H32Code

end Papers.arxiv_2502_18069
