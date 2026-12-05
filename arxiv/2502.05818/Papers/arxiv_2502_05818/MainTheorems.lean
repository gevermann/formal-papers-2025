module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham,
   and Nguyen D. Phuong, "On a theorem of Mattila in the p-adic setting", arXiv:2502.05818
   (2025-02-09), https://arxiv.org/abs/2502.05818. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05818/README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2502_05818.RigidMotionIncidences

/-!
# Main Theorems on Rotated Difference Sets Modulo Prime Powers (`arXiv:2502.05818`)

This module formalizes Sections 1 and 4 of B. Xue, T. Pham, L. Q. Hung, L. Q. Ham, and
N. D. Phuong, *On a theorem of Mattila in the p-adic setting* (`arXiv:2502.05818`), establishing
the density-condition sharpness examples, both main theorems on positive proportions of rotations
yielding large difference sets $g A - B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$, the density
condition comparisons, the balanced circle-lift example, the open balanced conjecture, and
non-vacuous proper-subset witnesses at $r = 2$.

## Main declarations

- `ZMod.density`, `ZMod.rotImage`, `ZMod.disjointTranslateFinset`, `ZMod.disjointTranslateCount`,
  `ZMod.card_sub_add_disjointTranslateCount`:
  densities $\delta_A = |A| / p^{2r}$, rotated sets $g A$, disjoint-translation counts
  $|\{\mathbf{z} : B \cap (gA + \mathbf{z}) = \emptyset\}|$, and the exact complement identity
  $|gA - B| + |\mathrm{disjoint}(g)| = p^{2r}$.
- `ZMod.modPProj`, `ZMod.modPKernelFinset`, `ZMod.cosetShift`,
  `ZMod.example_one_three_of_cosetUnion`, `ZMod.example_one_three`,
  `ZMod.example_one_three_sharpness`:
  cosets of $X = \ker((\mathbb{Z}/p^r\mathbb{Z})^2 \to (\mathbb{Z}/p\mathbb{Z})^2)$, Example
  `ex1.3`, and its $\gamma(p)$ sharpness corollary showing optimality of $\delta_A^{1/2} \delta_B
  \gg p^{-1}$.
- `ZMod.mattila_padic_mod_four_eq_three_explicit`, `ZMod.mattila_padic_mod_four_eq_three`:
  Theorem `thm:9.9` for $p \equiv 3 \pmod 4$ (with explicit constants $1/12$ and $1/20$, and in
  existential absolute-constant form).
- `ZMod.mattila_padic_mod_four_eq_one_explicit`, `ZMod.mattila_padic_mod_four_eq_one`:
  Theorem `thm:9.10` for $p \equiv 1 \pmod 4$ (with explicit constants $1/4$ and $1/20$, and in
  existential absolute-constant form).
- `ZMod.density_mul_ge_of_sqrt_mul_ge`, `ZMod.card_mul_ge_of_sqrt_mul_ge`,
  `ZMod.exists_density_prod_ge_not_sqrt_mul_ge`:
  implication and strict separation showing why Plancherel outperforms restriction duality when
  $p \equiv 1 \pmod 4$.
- `ZMod.modPUnitCircle`, `ZMod.balancedCircleLift`, `ZMod.balancedCircleLift_eq_cosetSum`,
  `ZMod.balanced_circle_lift_example`, `ZMod.exists_balanced_circle_lift_sublinear`,
  `ZMod.BalancedMattilaPadicConjecture`, `ZMod.balanced_mattila_of_sqrt_inv_le_density`:
  the balanced circle-lift construction $X + Y$, the open balanced conjecture, and an
  unconditional partial theorem for $\delta_A = \delta_B \ge 2 p^{-1/2}$.
- `ZMod.mattila_padic_mod_four_eq_three_r2_witness`,
  `ZMod.mattila_padic_mod_four_eq_one_r2_witness`:
  concrete non-vacuous $r = 2$ proper-subset witnesses for Theorems `thm:9.9` and `thm:9.10`.

## Source correspondence

- `arXiv:2502.05818`, Sections 1 & 4:
  - Density & difference notation (Section 1, lines 195–200): `ZMod.density`, `ZMod.rotImage`.
  - `\label{ex1.3}` & sharpness remark (Section 1, lines 211–214, 223):
    `ZMod.example_one_three_of_cosetUnion`, `ZMod.example_one_three`,
    `ZMod.example_one_three_sharpness`.
  - `\label{thm:9.9}` (Section 1, lines 218–221; Section 4 proof lines 709–751):
    `ZMod.mattila_padic_mod_four_eq_three_explicit`, `ZMod.mattila_padic_mod_four_eq_three`.
  - Density-condition comparison (Section 1, line 244; Section 4, line 754):
    `ZMod.density_mul_ge_of_sqrt_mul_ge`, `ZMod.card_mul_ge_of_sqrt_mul_ge`,
    `ZMod.exists_density_prod_ge_not_sqrt_mul_ge`.
  - `\label{thm:9.10}` (Section 1, lines 246–249; Section 4 proof lines 756–762):
    `ZMod.mattila_padic_mod_four_eq_one_explicit`, `ZMod.mattila_padic_mod_four_eq_one`.
  - Balanced circle-lift example (Section 1, line 250): `ZMod.balancedCircleLift`,
    `ZMod.balancedCircleLift_eq_cosetSum`, `ZMod.balanced_circle_lift_example`,
    `ZMod.exists_balanced_circle_lift_sublinear`.
  - Open balanced conjecture (Section 1, lines 251–254):
    `ZMod.BalancedMattilaPadicConjecture`, `ZMod.balanced_mattila_of_sqrt_inv_le_density`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Pointwise

namespace ZMod

open PaperLib.ZMod

section DensityAndDifferences

/-- The normalized density $\delta_A = |A| / p^{2r}$ of a subset
$A \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$. -/
noncomputable def density {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r))) : ℝ :=
  (A.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ)

/-- Definitional expansion of `ZMod.density`. -/
lemma density_def {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r))) :
    density A = (A.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ) := rfl

/-- `ZMod.density` is always nonnegative. -/
theorem density_nonneg {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r))) :
    0 ≤ density A := by
  rw [density_def]; positivity

/-- `ZMod.density` is at most $1$. -/
theorem density_le_one {p r : ℕ} [NeZero p] (A : Finset (Fin 2 → ZMod (p ^ r))) :
    density A ≤ 1 := by
  rw [density_def]
  have hp_pos : (0 : ℝ) < ((p ^ (2 * r) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos p) _)
  refine (div_le_one hp_pos).mpr ?_
  have hcard : A.card ≤ p ^ (2 * r) := by
    have h := Finset.card_le_univ A
    rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm] at h
  exact_mod_cast hcard

/-- The density of the empty set is $0$. -/
@[simp]
theorem density_empty (p r : ℕ) :
    density (∅ : Finset (Fin 2 → ZMod (p ^ r))) = 0 := by
  simp [density_def]

/-- The density of the entire plane $(\mathbb{Z}/p^r\mathbb{Z})^2$ is $1$. -/
@[simp]
theorem density_univ (p r : ℕ) [NeZero p] :
    density (Finset.univ : Finset (Fin 2 → ZMod (p ^ r))) = 1 := by
  rw [density_def, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_mul, mul_comm]
  exact div_self (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne p)))

/-- `ZMod.density A` is strictly positive if and only if $A$ is nonempty. -/
theorem density_pos_iff {p r : ℕ} [NeZero p] (A : Finset (Fin 2 → ZMod (p ^ r))) :
    0 < density A ↔ A.Nonempty := by
  have hp_pos : (0 : ℝ) < ((p ^ (2 * r) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos p) _)
  rw [density_def, div_pos_iff_of_pos_right hp_pos, Nat.cast_pos, Finset.card_pos]

/-- `ZMod.density A = 0` if and only if $A$ is empty. -/
theorem density_eq_zero_iff {p r : ℕ} [NeZero p] (A : Finset (Fin 2 → ZMod (p ^ r))) :
    density A = 0 ↔ A = ∅ := by
  have hp_ne : ((p ^ (2 * r) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne p))
  rw [density_def, div_eq_zero_iff, or_iff_left hp_ne, Nat.cast_eq_zero, Finset.card_eq_zero]

/-- The rotated image $g A = \{g \mathbf{x} : \mathbf{x} \in A\}$ for
$g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
def rotImage {p r : ℕ} (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (A : Finset (Fin 2 → ZMod (p ^ r))) : Finset (Fin 2 → ZMod (p ^ r)) :=
  A.image (g.1 *ᵥ ·)

/-- Definitional expansion of `ZMod.rotImage`. -/
lemma rotImage_def {p r : ℕ} (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (A : Finset (Fin 2 → ZMod (p ^ r))) :
    rotImage g A = A.image (g.1 *ᵥ ·) := rfl

/-- Membership characterization for `ZMod.rotImage`. -/
@[simp, grind =]
theorem mem_rotImage_iff {p r : ℕ} (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (A : Finset (Fin 2 → ZMod (p ^ r))) (y : Fin 2 → ZMod (p ^ r)) :
    y ∈ rotImage g A ↔ ∃ x ∈ A, g.1 *ᵥ x = y := by
  rw [rotImage_def, Finset.mem_image]

/-- Left multiplication by $g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$ preserves
cardinality: $|g A| = |A|$. -/
@[simp]
theorem card_rotImage_eq {p r : ℕ} (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (A : Finset (Fin 2 → ZMod (p ^ r))) :
    #(rotImage g A) = #A := by
  rw [rotImage_def]
  refine Finset.card_image_of_injective A fun x y hxy ↦ ?_
  have h := congrArg ((g⁻¹).1 *ᵥ ·) hxy
  rwa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
    Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
    Submonoid.coe_one, Matrix.one_mulVec] at h

/-- Rotating by the identity matrix leaves $A$ unchanged. -/
@[simp]
theorem rotImage_one {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r))) :
    rotImage (1 : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) A = A := by
  ext y; simp [Matrix.one_mulVec]

/-- Rotating the empty set yields the empty set. -/
@[simp]
theorem rotImage_empty {p r : ℕ} (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    rotImage g (∅ : Finset (Fin 2 → ZMod (p ^ r))) = ∅ := by
  simp [rotImage_def]

/-- Action compatibility of `ZMod.rotImage`. -/
theorem rotImage_mul {p r : ℕ}
    (g h : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (A : Finset (Fin 2 → ZMod (p ^ r))) :
    rotImage (g * h) A = rotImage g (rotImage h A) := by
  ext y
  simp only [mem_rotImage_iff, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨h.1 *ᵥ x, ⟨x, hx, rfl⟩, he⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, he⟩ ↦ ⟨x, hx, he⟩⟩

/-- The finset of translation vectors $\mathbf{z} \in (\mathbb{Z}/p^r\mathbb{Z})^2$ for which
$B \cap (g A + \mathbf{z}) = \emptyset$. -/
def disjointTranslateFinset (p r : ℕ) [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    Finset (Fin 2 → ZMod (p ^ r)) :=
  Finset.univ.filter fun z ↦ ∀ y ∈ A, g.1 *ᵥ y + z ∉ B

/-- Definitional expansion of `ZMod.disjointTranslateFinset`. -/
lemma disjointTranslateFinset_def (p r : ℕ) [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    disjointTranslateFinset p r A B g =
      Finset.univ.filter fun z ↦ ∀ y ∈ A, g.1 *ᵥ y + z ∉ B := rfl

/-- Membership characterization for `ZMod.disjointTranslateFinset`. -/
@[simp, grind =]
theorem mem_disjointTranslateFinset_iff (p r : ℕ) [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (z : Fin 2 → ZMod (p ^ r)) :
    z ∈ disjointTranslateFinset p r A B g ↔ ∀ y ∈ A, g.1 *ᵥ y + z ∉ B := by
  rw [disjointTranslateFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Equivalence between `z ∈ ZMod.disjointTranslateFinset p r A B g` and set disjointness
$B \cap (g A + \mathbf{z}) = \emptyset$. -/
theorem mem_disjointTranslateFinset_iff_disjoint (p r : ℕ) [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (z : Fin 2 → ZMod (p ^ r)) :
    z ∈ disjointTranslateFinset p r A B g ↔
      Disjoint B ((rotImage g A).image (· + z)) := by
  rw [mem_disjointTranslateFinset_iff, Finset.disjoint_right]
  refine ⟨fun hz x hx ↦ ?_, fun hdisj y hy hmem ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases (mem_rotImage_iff g A u).mp hu with ⟨y, hy, rfl⟩
    exact hz y hy
  · exact hdisj (Finset.mem_image.mpr ⟨g.1 *ᵥ y, (mem_rotImage_iff g A _).mpr ⟨y, hy, rfl⟩, rfl⟩)
      hmem

/-- The count $|\{\mathbf{z} \in (\mathbb{Z}/p^r\mathbb{Z})^2 : B \cap (g A + \mathbf{z}) =
\emptyset\}|$. -/
def disjointTranslateCount (p r : ℕ) [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℕ :=
  (disjointTranslateFinset p r A B g).card

/-- Definitional expansion of `ZMod.disjointTranslateCount`. -/
lemma disjointTranslateCount_def (p r : ℕ) [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    disjointTranslateCount p r A B g = (disjointTranslateFinset p r A B g).card := rfl

/-- Exact complement partition: $|g A - B| + |\mathrm{disjoint}(g)| = p^{2r}$. -/
theorem card_sub_add_disjointTranslateCount {p r : ℕ} [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    #(rotImage g A - B) + disjointTranslateCount p r A B g = p ^ (2 * r) := by
  have hneg : #(rotImage g A - B) = #(B - rotImage g A) := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
    · intro x hx; rcases Finset.mem_sub.mp hx with ⟨u, hu, b, hb, rfl⟩
      exact Finset.mem_sub.mpr ⟨b, hb, u, hu, by ring⟩
    · intro z hz; rcases Finset.mem_sub.mp hz with ⟨b, hb, u, hu, rfl⟩
      exact ⟨u - b, Finset.mem_sub.mpr ⟨u, hu, b, hb, rfl⟩, by ring⟩
  have hcomp : disjointTranslateFinset p r A B g = Finset.univ \ (B - rotImage g A) := by
    ext z
    rw [mem_disjointTranslateFinset_iff, Finset.mem_sdiff, and_iff_right (Finset.mem_univ _),
      Finset.mem_sub]
    refine ⟨?_, ?_⟩
    · rintro hz ⟨b, hb, u, hu, hbu⟩
      rcases (mem_rotImage_iff g A u).mp hu with ⟨y, hy, rfl⟩
      have heq : g.1 *ᵥ y + z = b := by linear_combination -hbu
      exact hz y hy (heq ▸ hb)
    · intro hnot y hy hmem
      exact hnot ⟨g.1 *ᵥ y + z, hmem, g.1 *ᵥ y, (mem_rotImage_iff g A _).mpr ⟨y, hy, rfl⟩,
        by ring⟩
  rw [hneg, disjointTranslateCount_def, hcomp, add_comm,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

end DensityAndDifferences

section ExampleOneThree

/-- Reduction homomorphism $(\mathbb{Z}/p^r\mathbb{Z})^2 \to (\mathbb{Z}/p\mathbb{Z})^2$
for $r \ge 1$. -/
def modPProj (p r : ℕ) (hr : 1 ≤ r) : (Fin 2 → ZMod (p ^ r)) →+ (Fin 2 → ZMod p) where
  toFun x i := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp only [Pi.add_apply, map_add]

/-- Definitional expansion of `ZMod.modPProj`. -/
lemma modPProj_def (p r : ℕ) (hr : 1 ≤ r) (x : Fin 2 → ZMod (p ^ r)) :
    modPProj p r hr x = fun i ↦ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i) := rfl

/-- Coordinatewise evaluation formula for `ZMod.modPProj`. -/
@[simp, grind =]
theorem modPProj_apply (p r : ℕ) (hr : 1 ≤ r) (x : Fin 2 → ZMod (p ^ r)) (i : Fin 2) :
    modPProj p r hr x i = ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i) := rfl

private lemma modPProj_mulVec (p r : ℕ) (hr : 1 ≤ r)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) (x : Fin 2 → ZMod (p ^ r)) :
    modPProj p r hr (M *ᵥ x) =
      (M.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))) *ᵥ modPProj p r hr x := by
  ext i
  simp only [modPProj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul,
    Matrix.map_apply]

/-- The subgroup $X = \{\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2 :
\mathbf{x} \equiv \mathbf{0} \pmod p\}$. -/
def modPKernelFinset (p r : ℕ) [NeZero p] (hr : 1 ≤ r) : Finset (Fin 2 → ZMod (p ^ r)) :=
  Finset.univ.filter fun x ↦ modPProj p r hr x = 0

/-- Definitional expansion of `ZMod.modPKernelFinset`. -/
lemma modPKernelFinset_def (p r : ℕ) [NeZero p] (hr : 1 ≤ r) :
    modPKernelFinset p r hr = Finset.univ.filter fun x ↦ modPProj p r hr x = 0 := rfl

/-- Membership characterization for `ZMod.modPKernelFinset`. -/
@[simp, grind =]
theorem mem_modPKernelFinset_iff (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (x : Fin 2 → ZMod (p ^ r)) :
    x ∈ modPKernelFinset p r hr ↔ modPProj p r hr x = 0 := by
  rw [modPKernelFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- The coset $\mathbf{u} + X$ inside $(\mathbb{Z}/p^r\mathbb{Z})^2$. -/
def cosetShift (p r : ℕ) [NeZero p] (hr : 1 ≤ r) (u : Fin 2 → ZMod (p ^ r)) :
    Finset (Fin 2 → ZMod (p ^ r)) :=
  (modPKernelFinset p r hr).image (u + ·)

/-- Definitional expansion of `ZMod.cosetShift`. -/
lemma cosetShift_def (p r : ℕ) [NeZero p] (hr : 1 ≤ r) (u : Fin 2 → ZMod (p ^ r)) :
    cosetShift p r hr u = (modPKernelFinset p r hr).image (u + ·) := rfl

/-- A coset $\mathbf{u} + X$ equals the fiber of `ZMod.modPProj p r hr` over
`ZMod.modPProj p r hr u`. -/
theorem cosetShift_eq_filter_modPProj (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (u : Fin 2 → ZMod (p ^ r)) :
    cosetShift p r hr u = Finset.univ.filter fun x ↦ modPProj p r hr x = modPProj p r hr u := by
  ext x
  rw [cosetShift_def, Finset.mem_image, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ?_, fun hx ↦ ⟨x - u, ?_, add_sub_cancel u x⟩⟩
  · rw [mem_modPKernelFinset_iff] at hk
    rw [← hkx, map_add, hk, add_zero]
  · rw [mem_modPKernelFinset_iff, map_sub, hx, sub_self]

/-- Exact cardinality $|X| = p^{2r - 2}$ of `ZMod.modPKernelFinset p r hr`. -/
theorem card_modPKernelFinset (p r : ℕ) [NeZero p] (hr : 1 ≤ r) :
    #(modPKernelFinset p r hr) = p ^ (2 * r - 2) := by
  have himg : modPKernelFinset p r hr =
      (Finset.univ : Finset (Fin 2 → ZMod (p ^ (r - 1)))).image (primePowScaleVec p r 1) := by
    ext x
    rw [mem_modPKernelFinset_iff, Finset.mem_image]
    have hcast : ∀ i : Fin 2, ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i) = 0 ↔
        p ∣ (x i).val := fun i ↦ by
      have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i) = ((x i).val : ZMod p) :=
        by conv_lhs => rw [← (x i).natCast_zmod_val, map_natCast]
      rw [h1, ZMod.natCast_eq_zero_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨v, _, hvx⟩ ↦ ?_⟩
    · have hdvd : ∀ i : Fin 2, p ∣ (x i).val := fun i ↦ (hcast i).mp (congrFun hx i)
      refine ⟨fun i ↦ (((x i).val / p : ℕ) : ZMod (p ^ (r - 1))), Finset.mem_univ _, ?_⟩
      have hps : p * p ^ (r - 1) = p ^ r := by
        nth_rw 1 [← pow_one p]; rw [← pow_add, Nat.add_sub_of_le hr]
      ext i
      apply ZMod.val_injective (p ^ r)
      rw [primePowScaleVec_apply, val_primePowScale hr, pow_one,
        ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hps.symm ▸ (x i).val_lt)),
        Nat.mul_div_cancel' (hdvd i)]
    · ext i
      refine (hcast i).mpr ?_
      rw [← hvx, primePowScaleVec_apply, val_primePowScale hr, pow_one]
      exact dvd_mul_right p _
  rw [himg, Finset.card_image_of_injective _ (primePowScaleVec_injective hr), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  congr 1; omega

/-- Every coset $\mathbf{u} + X$ has cardinality $p^{2r - 2}$. -/
@[simp]
theorem card_cosetShift (p r : ℕ) [NeZero p] (hr : 1 ≤ r) (u : Fin 2 → ZMod (p ^ r)) :
    #(cosetShift p r hr u) = p ^ (2 * r - 2) := by
  rw [cosetShift_def, Finset.card_image_of_injective _ (add_right_injective u),
    card_modPKernelFinset p r hr]

/-- Two cosets of $X$ are disjoint if and only if their reductions modulo $p$ differ. -/
theorem disjoint_cosetShift_iff (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (u₁ u₂ : Fin 2 → ZMod (p ^ r)) :
    Disjoint (cosetShift p r hr u₁) (cosetShift p r hr u₂) ↔
      modPProj p r hr u₁ ≠ modPProj p r hr u₂ := by
  rw [cosetShift_eq_filter_modPProj, cosetShift_eq_filter_modPProj, Finset.disjoint_left]
  refine ⟨fun hdisj heq ↦ hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩),
    fun hne x hx₁ hx₂ ↦ ?_⟩
  rw [Finset.mem_filter] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- General coset-union form of Example `ex1.3` (`main.tex` lines 211–214): for any disjoint unions
$A$ and $B$ of $m$ and $n$ cosets of $X$, $|A| = m p^{2r - 2}$, $|B| = n p^{2r - 2}$,
$|g A| \le m p^{2r - 2}$, and $|g A - B| \le m n p^{2r - 2}$ for every
$g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem example_one_three_of_cosetUnion {p r m n : ℕ} [NeZero p] (hr : 1 ≤ r)
    {U V A B : Finset (Fin 2 → ZMod (p ^ r))} (hU_card : U.card = m) (hV_card : V.card = n)
    (hU_disj : (U : Set (Fin 2 → ZMod (p ^ r))).PairwiseDisjoint (cosetShift p r hr))
    (hV_disj : (V : Set (Fin 2 → ZMod (p ^ r))).PairwiseDisjoint (cosetShift p r hr))
    (hA : A = U.biUnion (cosetShift p r hr)) (hB : B = V.biUnion (cosetShift p r hr)) :
    A.card = m * p ^ (2 * r - 2) ∧ B.card = n * p ^ (2 * r - 2) ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        #(rotImage g A) ≤ m * p ^ (2 * r - 2)) ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        #(rotImage g A - B) ≤ m * n * p ^ (2 * r - 2)) := by
  have hA_card : A.card = m * p ^ (2 * r - 2) := by
    rw [hA, Finset.card_biUnion (fun u₁ hu₁ u₂ hu₂ hne ↦ hU_disj hu₁ hu₂ hne)]
    simp [card_cosetShift, hU_card]
  have hB_card : B.card = n * p ^ (2 * r - 2) := by
    rw [hB, Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦ hV_disj hv₁ hv₂ hne)]
    simp [card_cosetShift, hV_card]
  refine ⟨hA_card, hB_card, fun g ↦ by rw [card_rotImage_eq, hA_card], fun g ↦ ?_⟩
  let gMod : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    g.1.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
  let W : Finset (Fin 2 → ZMod p) :=
    (U ×ˢ V).image fun uv ↦ gMod *ᵥ modPProj p r hr uv.1 - modPProj p r hr uv.2
  have hsub : rotImage g A - B ⊆ Finset.univ.filter fun z ↦ modPProj p r hr z ∈ W := by
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨ax, hax, b, hb, rfl⟩
    rcases (mem_rotImage_iff g A ax).mp hax with ⟨a, ha, rfl⟩
    rw [hA, Finset.mem_biUnion] at ha
    rcases ha with ⟨u, hu, hau⟩
    rw [hB, Finset.mem_biUnion] at hb
    rcases hb with ⟨v, hv, hbv⟩
    rw [cosetShift_eq_filter_modPProj, Finset.mem_filter] at hau hbv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩⟩
    rw [map_sub, modPProj_mulVec, hau.2, hbv.2]
  have hfilter_eq : (Finset.univ.filter fun z : Fin 2 → ZMod (p ^ r) ↦ modPProj p r hr z ∈ W) =
      W.biUnion fun c ↦ Finset.univ.filter fun z ↦ modPProj p r hr z = c := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hc ↦ ⟨modPProj p r hr z, hc, rfl⟩, fun ⟨c, hc, hzc⟩ ↦ hzc ▸ hc⟩
  have hfiber : ∀ c : Fin 2 → ZMod p,
      (Finset.univ.filter fun z : Fin 2 → ZMod (p ^ r) ↦ modPProj p r hr z = c).card =
        p ^ (2 * r - 2) := fun c ↦ by
    let u₀ : Fin 2 → ZMod (p ^ r) := fun i ↦ ((c i).val : ZMod (p ^ r))
    have hu₀ : modPProj p r hr u₀ = c := by
      ext i; rw [modPProj_apply, map_natCast, ZMod.natCast_zmod_val]
    have hcos := cosetShift_eq_filter_modPProj p r hr u₀
    rw [hu₀] at hcos; rw [← hcos, card_cosetShift]
  have hdisj_W : (W : Set (Fin 2 → ZMod p)).PairwiseDisjoint
      (fun c ↦ Finset.univ.filter fun z : Fin 2 → ZMod (p ^ r) ↦ modPProj p r hr z = c) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂; rw [Finset.mem_filter] at hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  have hcard_filter :
      (Finset.univ.filter fun z : Fin 2 → ZMod (p ^ r) ↦ modPProj p r hr z ∈ W).card =
        W.card * p ^ (2 * r - 2) := by
    rw [hfilter_eq, Finset.card_biUnion hdisj_W]; simp [hfiber]
  have hW_card : W.card ≤ m * n :=
    Finset.card_image_le.trans (by rw [Finset.card_product, hU_card, hV_card])
  calc #(rotImage g A - B)
      ≤ (Finset.univ.filter fun z : Fin 2 → ZMod (p ^ r) ↦ modPProj p r hr z ∈ W).card :=
        Finset.card_le_card hsub
    _ = W.card * p ^ (2 * r - 2) := hcard_filter
    _ ≤ (m * n) * p ^ (2 * r - 2) := Nat.mul_le_mul_right _ hW_card

private lemma exists_cosetUnion_of_le_sq {p r m : ℕ} [NeZero p] (hr : 1 ≤ r) (hm : m ≤ p ^ 2) :
    ∃ (U A : Finset (Fin 2 → ZMod (p ^ r))),
      U.card = m ∧ (U : Set (Fin 2 → ZMod (p ^ r))).PairwiseDisjoint (cosetShift p r hr) ∧
      A = U.biUnion (cosetShift p r hr) := by
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (huniv ▸ hm)
  let lift : (Fin 2 → ZMod p) → (Fin 2 → ZMod (p ^ r)) := fun c i ↦ ((c i).val : ZMod (p ^ r))
  have hproj_lift : ∀ c : Fin 2 → ZMod p, modPProj p r hr (lift c) = c := fun c ↦ by
    ext i; rw [modPProj_apply, map_natCast, ZMod.natCast_zmod_val]
  have hlift_inj : Function.Injective lift := fun c₁ c₂ h ↦ by
    have h' := congrArg (modPProj p r hr) h; rwa [hproj_lift, hproj_lift] at h'
  refine ⟨S.image lift, (S.image lift).biUnion (cosetShift p r hr),
    by rw [Finset.card_image_of_injective S hlift_inj, hS_card], ?_, rfl⟩
  intro u₁ hu₁ u₂ hu₂ hne
  dsimp only [Function.onFun]
  rw [disjoint_cosetShift_iff]
  rcases Finset.mem_image.mp hu₁ with ⟨c₁, _, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨c₂, _, rfl⟩
  rw [hproj_lift, hproj_lift]
  exact fun heq ↦ hne (congrArg lift heq)

/-- **Example `ex1.3`** (`main.tex` lines 211–214): for any $p \ne 0$, $r \ge 1$, and
$1 \le m, n \le p^2$, there exist nonempty subsets $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$
formed as disjoint unions of $m$ and $n$ cosets of $X$ such that $|A| = m p^{2r - 2}$,
$|B| = n p^{2r - 2}$, $|g A| \le m p^{2r - 2}$, and $|g A - B| \le m n p^{2r - 2}$ for all
$g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem example_one_three {p r m n : ℕ} [NeZero p] (hr : 1 ≤ r)
    (hm1 : 1 ≤ m) (hm2 : m ≤ p ^ 2) (hn1 : 1 ≤ n) (hn2 : n ≤ p ^ 2) :
    ∃ A B : Finset (Fin 2 → ZMod (p ^ r)),
      A.Nonempty ∧ B.Nonempty ∧
      A.card = m * p ^ (2 * r - 2) ∧ B.card = n * p ^ (2 * r - 2) ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        #(rotImage g A) ≤ m * p ^ (2 * r - 2)) ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        #(rotImage g A - B) ≤ m * n * p ^ (2 * r - 2)) := by
  obtain ⟨U, A, hU_card, hU_disj, hA⟩ := exists_cosetUnion_of_le_sq hr hm2
  obtain ⟨V, B, hV_card, hV_disj, hB⟩ := exists_cosetUnion_of_le_sq hr hn2
  obtain ⟨hAc, hBc, hrot, hdiff⟩ :=
    example_one_three_of_cosetUnion hr hU_card hV_card hU_disj hV_disj hA hB
  have hp_pos : 0 < p ^ (2 * r - 2) := pow_pos (NeZero.pos p) _
  exact ⟨A, B, Finset.card_pos.mp (hAc ▸ Nat.mul_pos hm1 hp_pos),
    Finset.card_pos.mp (hBc ▸ Nat.mul_pos hn1 hp_pos), hAc, hBc, hrot, hdiff⟩

/-- **Sharpness of Theorem `thm:9.9` via Example `ex1.3`** (`main.tex` line 223): for any
$p \ne 0$, $r \ge 1$, and $p^{-2} \le \gamma \le 1$, taking $m = 1$ and $n = \lfloor \gamma p^2
\rfloor$ yields nonempty subsets $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ satisfying
$\gamma p^{-1} - p^{-3} < \delta_A^{1/2} \delta_B \le \gamma p^{-1}$ while
$|g A - B| \le \gamma p^{2r}$ for every $g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem example_one_three_sharpness {p r : ℕ} [NeZero p] (hr : 1 ≤ r) {γ : ℝ}
    (hγ_lo : ((p ^ 2 : ℕ) : ℝ)⁻¹ ≤ γ) (hγ_hi : γ ≤ 1) :
    ∃ A B : Finset (Fin 2 → ZMod (p ^ r)),
      A.Nonempty ∧ B.Nonempty ∧
      γ * (p : ℝ)⁻¹ - ((p ^ 3 : ℕ) : ℝ)⁻¹ < (density A) ^ ((1 : ℝ) / 2) * density B ∧
      (density A) ^ ((1 : ℝ) / 2) * density B ≤ γ * (p : ℝ)⁻¹ ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        (#(rotImage g A - B) : ℝ) ≤ γ * ((p ^ (2 * r) : ℕ) : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos p) 2)
  let n : ℕ := Nat.floor (γ * ((p ^ 2 : ℕ) : ℝ))
  have hγ_nonneg : 0 ≤ γ := (inv_pos.mpr hp2_pos).le.trans hγ_lo
  have h1_le_mul : (1 : ℝ) ≤ γ * ((p ^ 2 : ℕ) : ℝ) :=
    (inv_mul_cancel₀ hp2_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hγ_lo hp2_pos.le)
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast h1_le_mul)
  have hn2 : n ≤ p ^ 2 := Nat.floor_le_of_le (by nlinarith)
  obtain ⟨A, B, hAne, hBne, hAc, hBc, _, hdiff⟩ :=
    example_one_three hr le_rfl (one_le_pow₀ (NeZero.one_le)) hn1 hn2
  have hpow2r : p ^ (2 * r) = p ^ 2 * p ^ (2 * r - 2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hp2r2_ne : (p : ℝ) ^ (2 * r - 2) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hdensA : (density A) ^ ((1 : ℝ) / 2) = (p : ℝ)⁻¹ := by
    have hdiv : (p : ℝ) ^ (2 * r - 2) / ((p : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2)) =
        ((p : ℝ) ^ 2)⁻¹ := by
      field_simp [hp_pos.ne']
    rw [density_def, hAc, one_mul, hpow2r]
    push_cast
    rw [hdiv, Real.inv_rpow (by positivity), ← Real.rpow_natCast (p : ℝ) 2,
      ← Real.rpow_mul hp_pos.le, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hdensB : density B = (n : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
    rw [density_def, hBc, hpow2r]
    push_cast
    exact mul_div_mul_right _ _ hp2r2_ne
  have hn_le : (n : ℝ) ≤ γ * ((p ^ 2 : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg hγ_nonneg hp2_pos.le)
  have hn_gt : γ * ((p ^ 2 : ℕ) : ℝ) - 1 < (n : ℝ) :=
    Nat.sub_one_lt_floor (γ * ((p ^ 2 : ℕ) : ℝ))
  have hprod_le : (density A) ^ ((1 : ℝ) / 2) * density B ≤ γ * (p : ℝ)⁻¹ := by
    rw [hdensA, hdensB]
    calc (p : ℝ)⁻¹ * ((n : ℝ) / ((p ^ 2 : ℕ) : ℝ))
        ≤ (p : ℝ)⁻¹ * ((γ * ((p ^ 2 : ℕ) : ℝ)) / ((p ^ 2 : ℕ) : ℝ)) := by gcongr
      _ = γ * (p : ℝ)⁻¹ := by rw [mul_div_cancel_right₀ _ hp2_pos.ne', mul_comm]
  have hprod_gt : γ * (p : ℝ)⁻¹ - ((p ^ 3 : ℕ) : ℝ)⁻¹ <
      (density A) ^ ((1 : ℝ) / 2) * density B := by
    rw [hdensA, hdensB]
    have hid : γ * (p : ℝ)⁻¹ - ((p ^ 3 : ℕ) : ℝ)⁻¹ =
        (p : ℝ)⁻¹ * ((γ * ((p ^ 2 : ℕ) : ℝ) - 1) / ((p ^ 2 : ℕ) : ℝ)) := by
      push_cast; field_simp [hp_pos.ne']
    rw [hid]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hn_gt hp2_pos) (inv_pos.mpr hp_pos)
  refine ⟨A, B, hAne, hBne, hprod_gt, hprod_le, fun g ↦ ?_⟩
  calc (#(rotImage g A - B) : ℝ)
      ≤ ((1 * n * p ^ (2 * r - 2) : ℕ) : ℝ) := by exact_mod_cast hdiff g
    _ = (n : ℝ) * ((p ^ (2 * r - 2) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (γ * ((p ^ 2 : ℕ) : ℝ)) * ((p ^ (2 * r - 2) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hn_le (by positivity)
    _ = γ * ((p ^ (2 * r) : ℕ) : ℝ) := by rw [mul_assoc, ← Nat.cast_mul, ← hpow2r]

end ExampleOneThree

section MainTheorems

private lemma mod_four_eq_one_or_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.eq_two_or_odd
  omega

private lemma nonempty_of_sqrt_density_prod_pos {p r : ℕ} [NeZero p]
    {A B : Finset (Fin 2 → ZMod (p ^ r))}
    (hdens : 2 * (p : ℝ)⁻¹ ≤ (density A) ^ ((1 : ℝ) / 2) * density B) :
    A.Nonempty ∧ B.Nonempty := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  refine ⟨?_, ?_⟩
  · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, density_empty, Real.zero_rpow (by norm_num), zero_mul] at hdens
    linarith [inv_pos.mpr hp_pos]
  · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, density_empty, mul_zero] at hdens
    linarith [inv_pos.mpr hp_pos]

private lemma nonempty_of_density_prod_pos {p r : ℕ} [NeZero p]
    {A B : Finset (Fin 2 → ZMod (p ^ r))}
    (hdens : 2 * (p : ℝ)⁻¹ ≤ density A * density B) :
    A.Nonempty ∧ B.Nonempty := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  refine ⟨?_, ?_⟩
  · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, density_empty, zero_mul] at hdens; linarith [inv_pos.mpr hp_pos]
  · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, density_empty, mul_zero] at hdens; linarith [inv_pos.mpr hp_pos]

private lemma disjointTranslateFinset_sigma_props {p r : ℕ} [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (Gtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))))
    (hGtilde : Gtilde = Finset.univ.filter fun g ↦
      (19 / 20 : ℝ) * ((p ^ (2 * r) : ℕ) : ℝ) ≤ (disjointTranslateCount p r A B g : ℝ))
    (hGne : Gtilde.Nonempty) :
    ∃ Rtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
        (Fin 2 → ZMod (p ^ r))),
      (19 / 20 : ℝ) * (p : ℝ) ^ (2 * r) * (Gtilde.card : ℝ) ≤ (Rtilde.card : ℝ) ∧
      (0 : ℝ) < Rtilde.card ∧
      rigidMotionIncidenceCount (B ×ˢ A) Rtilde = 0 := by
  have hP2r_pos : (0 : ℝ) < ((p ^ (2 * r) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos p) _)
  let Rtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r))) :=
    Finset.univ.filter fun r₀ ↦ r₀.1 ∈ Gtilde ∧ r₀.2 ∈ disjointTranslateFinset p r A B r₀.1
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun r₀ :
      Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r)) ↦ r₀.1)
    (s := Rtilde) (t := Gtilde) (fun r₀ hr₀ ↦ (Finset.mem_filter.mp hr₀).2.1)
  have hR_card : Rtilde.card = ∑ g ∈ Gtilde, disjointTranslateCount p r A B g := by
    rw [hfib]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [disjointTranslateCount_def]
    refine Finset.card_bij (fun r₀ _ ↦ r₀.2)
      (fun r₀ hr₀ ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at hr₀
        exact hr₀.2 ▸ hr₀.1.2.2)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        rw [Finset.mem_filter] at hr₁ hr₂
        exact Prod.ext (hr₁.2.trans hr₂.2.symm) heq)
      (fun z hz ↦ ⟨(g, z), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hz⟩, rfl⟩, rfl⟩)
  have hR_lb : (19 / 20 : ℝ) * (p : ℝ) ^ (2 * r) * (Gtilde.card : ℝ) ≤ (Rtilde.card : ℝ) := by
    rw [hR_card, Nat.cast_sum]
    calc (19 / 20 : ℝ) * (p : ℝ) ^ (2 * r) * (Gtilde.card : ℝ)
        = ∑ _g ∈ Gtilde, (19 / 20 : ℝ) * ((p ^ (2 * r) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ g ∈ Gtilde, (disjointTranslateCount p r A B g : ℝ) :=
            Finset.sum_le_sum fun g hg ↦ by
              rw [hGtilde, Finset.mem_filter] at hg; exact hg.2
  have hR_pos : (0 : ℝ) < Rtilde.card :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (by exact_mod_cast hP2r_pos))
      (Nat.cast_pos.mpr hGne.card_pos)) hR_lb
  have hI0 : rigidMotionIncidenceCount (B ×ˢ A) Rtilde = 0 :=
    rigidMotionIncidenceCount_eq_zero_of_disjoint A B Rtilde fun r₀ hr₀ ↦
      (mem_disjointTranslateFinset_iff p r A B r₀.1 r₀.2).mp (Finset.mem_filter.mp hr₀).2.2
  exact ⟨Rtilde, hR_lb, hR_pos, hI0⟩

private lemma card_sub_filter_ge_of_disjointTranslate_bound {p r : ℕ} [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (Gtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))))
    (hGtilde : Gtilde = Finset.univ.filter fun g ↦
      (19 / 20 : ℝ) * ((p ^ (2 * r) : ℕ) : ℝ) ≤ (disjointTranslateCount p r A B g : ℝ))
    {c : ℝ}
    (hc : (Gtilde.card : ℝ) ≤
      (1 - c) * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ)) :
    c * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
      ((Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
        ((1 : ℝ) / 20) * ((p ^ (2 * r) : ℕ) : ℝ) ≤
          ((rotImage g A - B).card : ℝ)).card : ℝ) := by
  let Ggood : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :=
    Finset.univ.filter fun g ↦
      ((1 : ℝ) / 20) * ((p ^ (2 * r) : ℕ) : ℝ) ≤ ((rotImage g A - B).card : ℝ)
  have hsub : Finset.univ \ Gtilde ⊆ Ggood := by
    intro g hg
    rw [Finset.mem_sdiff, hGtilde, Finset.mem_filter, not_and] at hg
    have hnot := hg.2 (Finset.mem_univ g)
    push Not at hnot
    have hcomp : ((rotImage g A - B).card : ℝ) + (disjointTranslateCount p r A B g : ℝ) =
        ((p ^ (2 * r) : ℕ) : ℝ) := by
      exact_mod_cast card_sub_add_disjointTranslateCount A B g
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hnat : (Finset.univ \ Gtilde).card + Gtilde.card =
      Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hreal : ((Finset.univ \ Gtilde).card : ℝ) + (Gtilde.card : ℝ) =
      (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) := by
    exact_mod_cast hnat
  have hle : ((Finset.univ \ Gtilde).card : ℝ) ≤ (Ggood.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith

private lemma mod_four_eq_three_tilde_bound {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hr : 1 ≤ r) {A B : Finset (Fin 2 → ZMod (p ^ r))} (hA_pos : (0 : ℝ) < A.card)
    (hB_pos : (0 : ℝ) < B.card)
    {Rtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))} (hR_pos : (0 : ℝ) < Rtilde.card)
    (hI0 : rigidMotionIncidenceCount (B ×ˢ A) Rtilde = 0) :
    (A.card : ℝ) * (B.card : ℝ) ^ 2 * (Rtilde.card : ℝ) ^ 2 ≤ 3 * (p : ℝ) ^ (12 * r - 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hinc := abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_three hp4 hr B A Rtilde
  rw [hI0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hinc
  have hpow4 := pow_le_pow_left₀ (by positivity) hinc 4
  have hprod_BA : ((B ×ˢ A).card : ℝ) = (B.card : ℝ) * (A.card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
  have h_lhs4 :
      (((B ×ˢ A).card : ℝ) * (Rtilde.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ)) ^ 4 =
        (B.card : ℝ) ^ 4 * (A.card : ℝ) ^ 4 * (Rtilde.card : ℝ) ^ 4 / (p : ℝ) ^ (8 * r) := by
    rw [hprod_BA]; push_cast; rw [div_pow, mul_pow, mul_pow, ← pow_mul]; congr 1; ring
  have hr_sub : ((r : ℝ) - 1 / 2) * (4 : ℕ) = ((4 * r - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 4 * r)]; push_cast; ring
  have h_rhs4 :
      ((3 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((r : ℝ) - 1 / 2) *
          ((B ×ˢ A).card : ℝ) ^ ((1 : ℝ) / 2) * (Rtilde.card : ℝ) ^ ((1 : ℝ) / 2) *
          (A.card : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 =
        3 * (p : ℝ) ^ (4 * r - 2) * (B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 *
          (Rtilde.card : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast hp_pos.le,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
      hr_sub, Real.rpow_natCast,
      show ((1 : ℝ) / 2) * (4 : ℕ) = 2 by norm_num, Real.rpow_ofNat, Real.rpow_ofNat,
      Real.rpow_one, hprod_BA, mul_pow]
    ring
  rw [h_lhs4, h_rhs4] at hpow4
  have hfac_pos : 0 < (B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * (Rtilde.card : ℝ) ^ 2 /
      (p : ℝ) ^ (8 * r) := by positivity
  have hp_eq : (p : ℝ) ^ (12 * r - 2) = (p : ℝ) ^ (4 * r - 2) * (p : ℝ) ^ (8 * r) := by
    rw [← pow_add]; congr 1; omega
  have hmul : ((B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * (Rtilde.card : ℝ) ^ 2 /
        (p : ℝ) ^ (8 * r)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2 * (Rtilde.card : ℝ) ^ 2) ≤
      ((B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * (Rtilde.card : ℝ) ^ 2 /
        (p : ℝ) ^ (8 * r)) * (3 * (p : ℝ) ^ (12 * r - 2)) := by
    have hl : ((B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * (Rtilde.card : ℝ) ^ 2 /
          (p : ℝ) ^ (8 * r)) * ((A.card : ℝ) * (B.card : ℝ) ^ 2 * (Rtilde.card : ℝ) ^ 2) =
        (B.card : ℝ) ^ 4 * (A.card : ℝ) ^ 4 * (Rtilde.card : ℝ) ^ 4 / (p : ℝ) ^ (8 * r) := by ring
    have hr_eq : ((B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * (Rtilde.card : ℝ) ^ 2 /
          (p : ℝ) ^ (8 * r)) * (3 * (p : ℝ) ^ (12 * r - 2)) =
        3 * (p : ℝ) ^ (4 * r - 2) * (B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 3 *
          (Rtilde.card : ℝ) ^ 2 := by
      rw [hp_eq]; field_simp [hp_pos.ne']
    rwa [hl, hr_eq]
  exact le_of_mul_le_mul_left hmul hfac_pos

private lemma mod_four_eq_one_tilde_bound {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A B : Finset (Fin 2 → ZMod (p ^ r))} (hA_pos : (0 : ℝ) < A.card) (hB_pos : (0 : ℝ) < B.card)
    {Rtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))} (hr : 1 ≤ r) (hR_pos : (0 : ℝ) < Rtilde.card)
    (hI0 : rigidMotionIncidenceCount (B ×ˢ A) Rtilde = 0) :
    (A.card : ℝ) * (B.card : ℝ) * (Rtilde.card : ℝ) ≤ (p : ℝ) ^ (7 * r - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hinc := abs_rigidMotionIncidenceCount_sub_le hp2 B A Rtilde
  rw [hI0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hinc
  have hsq := pow_le_pow_left₀ (by positivity) hinc 2
  have hprod_BA : ((B ×ˢ A).card : ℝ) = (B.card : ℝ) * (A.card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
  have h_lhs2 :
      (((B ×ˢ A).card : ℝ) * (Rtilde.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ)) ^ 2 =
        (B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 * (Rtilde.card : ℝ) ^ 2 / (p : ℝ) ^ (4 * r) := by
    rw [hprod_BA]; push_cast; rw [div_pow, mul_pow, mul_pow, ← pow_mul]; congr 1; ring
  have hr_sub : (3 * (r : ℝ) - 1) / 2 * (2 : ℕ) = ((3 * r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * r)]; push_cast; ring
  have h_rhs2 :
      ((p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) * ((B ×ˢ A).card : ℝ) ^ ((1 : ℝ) / 2) *
          (Rtilde.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 =
        (p : ℝ) ^ (3 * r - 1) * (B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hp_pos.le,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      hr_sub, Real.rpow_natCast, show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      Real.rpow_one, hprod_BA]
    ring
  rw [h_lhs2, h_rhs2] at hsq
  have hfac_pos : 0 < (B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) / (p : ℝ) ^ (4 * r) := by
    positivity
  have hp_eq : (p : ℝ) ^ (7 * r - 1) = (p : ℝ) ^ (3 * r - 1) * (p : ℝ) ^ (4 * r) := by
    rw [← pow_add]; congr 1; omega
  have hmul : ((B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) / (p : ℝ) ^ (4 * r)) *
        ((A.card : ℝ) * (B.card : ℝ) * (Rtilde.card : ℝ)) ≤
      ((B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) / (p : ℝ) ^ (4 * r)) *
        (p : ℝ) ^ (7 * r - 1) := by
    have hl : ((B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) / (p : ℝ) ^ (4 * r)) *
          ((A.card : ℝ) * (B.card : ℝ) * (Rtilde.card : ℝ)) =
        (B.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 * (Rtilde.card : ℝ) ^ 2 / (p : ℝ) ^ (4 * r) := by ring
    have hr_eq : ((B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) / (p : ℝ) ^ (4 * r)) *
          (p : ℝ) ^ (7 * r - 1) =
        (p : ℝ) ^ (3 * r - 1) * (B.card : ℝ) * (A.card : ℝ) * (Rtilde.card : ℝ) := by
      rw [hp_eq]; field_simp [hp_pos.ne']
    rwa [hl, hr_eq]
  exact le_of_mul_le_mul_left hmul hfac_pos

/-- **Main Theorem for $p \equiv 3 \pmod 4$, explicit form** (`main.tex` Theorem `thm:9.9`,
lines 218–221): for any prime $p \equiv 3 \pmod 4$, $r \ge 1$, and subsets
$A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ satisfying $\delta_A^{1/2} \delta_B \ge 2 p^{-1}$,
at least $\frac{1}{12} |G_r|$ rotations $g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$ satisfy
$|g A - B| \ge \frac{1}{20} p^{2r}$. -/
theorem mattila_padic_mod_four_eq_three_explicit {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r)
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (hdens : 2 * (p : ℝ)⁻¹ ≤ (density A) ^ ((1 : ℝ) / 2) * density B) :
    ((1 : ℝ) / 12) * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
      ((Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
        ((1 : ℝ) / 20) * ((p ^ (2 * r) : ℕ) : ℝ) ≤
          ((rotImage g A - B).card : ℝ)).card : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨hAne, hBne⟩ := nonempty_of_sqrt_density_prod_pos hdens
  let Gtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :=
    Finset.univ.filter fun g ↦
      (19 / 20 : ℝ) * ((p ^ (2 * r) : ℕ) : ℝ) ≤ (disjointTranslateCount p r A B g : ℝ)
  refine card_sub_filter_ge_of_disjointTranslate_bound A B Gtilde rfl ?_
  rw [show (1 - (1 : ℝ) / 12) = (11 : ℝ) / 12 by norm_num]
  by_cases hGne : Gtilde.Nonempty
  · obtain ⟨Rtilde, hR_lb, hR_pos, hI0⟩ :=
      disjointTranslateFinset_sigma_props A B Gtilde rfl hGne
    have hinc_clean := mod_four_eq_three_tilde_bound hp4 hr
      (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos) hR_pos hI0
    have hdens_sq : (2 * (p : ℝ)⁻¹) ^ 2 ≤ ((density A) ^ ((1 : ℝ) / 2) * density B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdens 2
    have hdens_lhs : (2 * (p : ℝ)⁻¹) ^ 2 = 4 * ((p : ℝ) ^ 2)⁻¹ := by ring
    have hdens_rhs : ((density A) ^ ((1 : ℝ) / 2) * density B) ^ 2 =
        (A.card : ℝ) * (B.card : ℝ) ^ 2 / (p : ℝ) ^ (6 * r) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (density_nonneg A),
        show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, density_def, density_def]
      push_cast
      rw [div_pow, ← pow_mul, show 2 * r * 2 = 4 * r by ring, div_mul_div_comm, ← pow_add,
        show 2 * r + 4 * r = 6 * r by ring]
    rw [hdens_lhs, hdens_rhs] at hdens_sq
    have hAB_lb : 4 * (p : ℝ) ^ (6 * r - 2) ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
      have hp_eq : (p : ℝ) ^ (6 * r) = (p : ℝ) ^ 2 * (p : ℝ) ^ (6 * r - 2) := by
        rw [← pow_add]; congr 1; omega
      have hmul := mul_le_mul_of_nonneg_right hdens_sq (pow_nonneg hp_pos.le (6 * r))
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hp_pos.ne')] at hmul
      calc 4 * (p : ℝ) ^ (6 * r - 2)
          = 4 * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) ^ 2 * (p : ℝ) ^ (6 * r - 2)) := by
              field_simp [hp_pos.ne']
        _ = 4 * ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ (6 * r) := by rw [hp_eq]
        _ ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2 := hmul
    have hR_sq : (Rtilde.card : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * (p : ℝ) ^ (6 * r) := by
      have h1 : 4 * (p : ℝ) ^ (6 * r - 2) * (Rtilde.card : ℝ) ^ 2 ≤
          3 * (p : ℝ) ^ (12 * r - 2) :=
        (mul_le_mul_of_nonneg_right hAB_lb (sq_nonneg _)).trans hinc_clean
      have hp_eq : (p : ℝ) ^ (12 * r - 2) = (p : ℝ) ^ (6 * r - 2) * (p : ℝ) ^ (6 * r) := by
        rw [← pow_add]; congr 1; omega
      rw [hp_eq] at h1
      exact le_of_mul_le_mul_left (by linarith : (4 * (p : ℝ) ^ (6 * r - 2)) *
        (Rtilde.card : ℝ) ^ 2 ≤ (4 * (p : ℝ) ^ (6 * r - 2)) * ((3 / 4 : ℝ) * (p : ℝ) ^ (6 * r)))
        (by positivity)
    have hR_lb_sq : ((19 / 20 : ℝ) * (p : ℝ) ^ (2 * r) * (Gtilde.card : ℝ)) ^ 2 ≤
        (Rtilde.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hR_lb 2
    have hG_sq : (Gtilde.card : ℝ) ^ 2 ≤ ((11 : ℝ) / 12 * (p : ℝ) ^ r) ^ 2 := by
      have h1 : ((19 / 20 : ℝ) ^ 2 * (p : ℝ) ^ (4 * r)) * (Gtilde.card : ℝ) ^ 2 ≤
          (3 / 4 : ℝ) * (p : ℝ) ^ (6 * r) := by
        have hl : ((19 / 20 : ℝ) ^ 2 * (p : ℝ) ^ (4 * r)) * (Gtilde.card : ℝ) ^ 2 =
            ((19 / 20 : ℝ) * (p : ℝ) ^ (2 * r) * (Gtilde.card : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul]; congr 1; ring
        exact hl ▸ hR_lb_sq.trans hR_sq
      have hpow_eq : (p : ℝ) ^ (6 * r) = (p : ℝ) ^ (4 * r) * (p : ℝ) ^ (2 * r) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_eq] at h1
      have hp_sq : ((p : ℝ) ^ r) ^ 2 = (p : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
      have hconst : (3 / 4 : ℝ) ≤ (19 / 20 : ℝ) ^ 2 * ((11 : ℝ) / 12) ^ 2 := by norm_num
      have h2 : ((19 / 20 : ℝ) ^ 2 * (p : ℝ) ^ (4 * r)) * (Gtilde.card : ℝ) ^ 2 ≤
          ((19 / 20 : ℝ) ^ 2 * (p : ℝ) ^ (4 * r)) * (((11 : ℝ) / 12 * (p : ℝ) ^ r) ^ 2) := by
        rw [mul_pow, hp_sq]
        calc ((19 / 20 : ℝ) ^ 2 * (p : ℝ) ^ (4 * r)) * (Gtilde.card : ℝ) ^ 2
            ≤ (3 / 4 : ℝ) * ((p : ℝ) ^ (4 * r) * (p : ℝ) ^ (2 * r)) := h1
          _ ≤ ((19 / 20 : ℝ) ^ 2 * ((11 : ℝ) / 12) ^ 2) *
                ((p : ℝ) ^ (4 * r) * (p : ℝ) ^ (2 * r)) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = ((19 / 20 : ℝ) ^ 2 * (p : ℝ) ^ (4 * r)) *
                (((11 : ℝ) / 12) ^ 2 * (p : ℝ) ^ (2 * r)) := by ring
      exact le_of_mul_le_mul_left h2 (by positivity)
    have hGr_lb : (p : ℝ) ^ r ≤
        (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) := by
      rw [card_so2_prime_pow_of_mod_four_eq_three hp4 hr, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one]
      have hpow : (p : ℝ) ^ r = (p : ℝ) ^ (r - 1) * (p : ℝ) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      exact hpow ▸ mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (le_of_sq_le_sq hG_sq (by positivity)).trans
      (mul_le_mul_of_nonneg_left hGr_lb (by norm_num))
  · rw [Finset.not_nonempty_iff_eq_empty] at hGne
    rw [hGne, Finset.card_empty, Nat.cast_zero]; positivity

/-- **Main Theorem for $p \equiv 3 \pmod 4$** (`main.tex` Theorem `thm:9.9`, lines 218–221):
there exist absolute constants $c_1, c_2 > 0$ such that for any prime $p \equiv 3 \pmod 4$,
$r \ge 1$, and $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ with
$\delta_A^{1/2} \delta_B \ge 2 p^{-1}$, at least $c_1 |G_r|$ rotations $g$ satisfy
$|g A - B| \ge c_2 p^{2r}$. -/
theorem mattila_padic_mod_four_eq_three :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {p r : ℕ} [Fact p.Prime], p % 4 = 3 → 1 ≤ r →
        ∀ A B : Finset (Fin 2 → ZMod (p ^ r)),
          2 * (p : ℝ)⁻¹ ≤ (density A) ^ ((1 : ℝ) / 2) * density B →
            c₁ * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
              ((Finset.univ.filter fun g :
                  Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
                c₂ * ((p ^ (2 * r) : ℕ) : ℝ) ≤ ((rotImage g A - B).card : ℝ)).card : ℝ) :=
  ⟨1 / 12, by norm_num, 1 / 20, by norm_num, fun hp4 hr A B hdens ↦
    mattila_padic_mod_four_eq_three_explicit hp4 hr A B hdens⟩

/-- **Main Theorem for $p \equiv 1 \pmod 4$, explicit form** (`main.tex` Theorem `thm:9.10`,
lines 246–249): for any prime $p \equiv 1 \pmod 4$, $r \ge 1$, and subsets
$A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ satisfying $\delta_A \delta_B \ge 2 p^{-1}$,
at least $\frac{1}{4} |G_r|$ rotations $g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$ satisfy
$|g A - B| \ge \frac{1}{20} p^{2r}$. -/
theorem mattila_padic_mod_four_eq_one_explicit {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r)
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (hdens : 2 * (p : ℝ)⁻¹ ≤ density A * density B) :
    ((1 : ℝ) / 4) * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
      ((Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
        ((1 : ℝ) / 20) * ((p ^ (2 * r) : ℕ) : ℝ) ≤
          ((rotImage g A - B).card : ℝ)).card : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨hAne, hBne⟩ := nonempty_of_density_prod_pos hdens
  let Gtilde : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :=
    Finset.univ.filter fun g ↦
      (19 / 20 : ℝ) * ((p ^ (2 * r) : ℕ) : ℝ) ≤ (disjointTranslateCount p r A B g : ℝ)
  refine card_sub_filter_ge_of_disjointTranslate_bound A B Gtilde rfl ?_
  rw [show (1 - (1 : ℝ) / 4) = (3 : ℝ) / 4 by norm_num]
  by_cases hGne : Gtilde.Nonempty
  · obtain ⟨Rtilde, hR_lb, hR_pos, hI0⟩ :=
      disjointTranslateFinset_sigma_props A B Gtilde rfl hGne
    have hinc_clean := mod_four_eq_one_tilde_bound hp2
      (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos) hr hR_pos hI0
    have hAB_lb : 2 * (p : ℝ) ^ (4 * r - 1) ≤ (A.card : ℝ) * (B.card : ℝ) := by
      have hd : 2 * (p : ℝ)⁻¹ ≤ (A.card : ℝ) * (B.card : ℝ) / (p : ℝ) ^ (4 * r) := by
        refine hdens.trans_eq ?_
        rw [density_def, density_def]
        push_cast
        rw [div_mul_div_comm, ← pow_add, show 2 * r + 2 * r = 4 * r by ring]
      have hmul := mul_le_mul_of_nonneg_right hd (pow_nonneg hp_pos.le (4 * r))
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hp_pos.ne')] at hmul
      have hp_eq : (p : ℝ) ^ (4 * r) = (p : ℝ) * (p : ℝ) ^ (4 * r - 1) := by
        conv_lhs => rw [show 4 * r = (4 * r - 1) + 1 by omega, pow_succ]
        ring
      rw [hp_eq] at hmul
      calc 2 * (p : ℝ) ^ (4 * r - 1) = 2 * (p : ℝ)⁻¹ * ((p : ℝ) * (p : ℝ) ^ (4 * r - 1)) := by
            field_simp [hp_pos.ne']
        _ ≤ (A.card : ℝ) * (B.card : ℝ) := hmul
    have hR_le : (Rtilde.card : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (3 * r) := by
      have h1 : 2 * (p : ℝ) ^ (4 * r - 1) * (Rtilde.card : ℝ) ≤ (p : ℝ) ^ (7 * r - 1) :=
        (mul_le_mul_of_nonneg_right hAB_lb (Nat.cast_nonneg _)).trans hinc_clean
      have hp_eq : (p : ℝ) ^ (7 * r - 1) = (p : ℝ) ^ (4 * r - 1) * (p : ℝ) ^ (3 * r) := by
        rw [← pow_add]; congr 1; omega
      rw [hp_eq] at h1
      exact le_of_mul_le_mul_left (by linarith : (2 * (p : ℝ) ^ (4 * r - 1)) * (Rtilde.card : ℝ) ≤
        (2 * (p : ℝ) ^ (4 * r - 1)) * ((1 / 2 : ℝ) * (p : ℝ) ^ (3 * r))) (by positivity)
    have hG_pr : (Gtilde.card : ℝ) ≤ (10 / 19 : ℝ) * (p : ℝ) ^ r := by
      have h1 : (19 / 20 : ℝ) * (p : ℝ) ^ (2 * r) * (Gtilde.card : ℝ) ≤
          (1 / 2 : ℝ) * (p : ℝ) ^ (3 * r) := hR_lb.trans hR_le
      have hp_eq : (p : ℝ) ^ (3 * r) = (p : ℝ) ^ (2 * r) * (p : ℝ) ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [hp_eq] at h1
      exact le_of_mul_le_mul_left (by linarith : ((19 / 20 : ℝ) * (p : ℝ) ^ (2 * r)) *
        (Gtilde.card : ℝ) ≤ ((19 / 20 : ℝ) * (p : ℝ) ^ (2 * r)) * ((10 / 19 : ℝ) * (p : ℝ) ^ r))
        (by positivity)
    have hGr_lb : (4 / 5 : ℝ) * (p : ℝ) ^ r ≤
        (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) := by
      rw [card_so2_prime_pow_of_mod_four_eq_one hp4 hr, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.one_le, Nat.cast_one]
      have hpow : (p : ℝ) ^ r = (p : ℝ) ^ (r - 1) * (p : ℝ) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp_ge5
      calc (4 / 5 : ℝ) * (p : ℝ) ^ r = (p : ℝ) ^ (r - 1) * ((4 / 5 : ℝ) * (p : ℝ)) := by
            rw [hpow]; ring
        _ ≤ (p : ℝ) ^ (r - 1) * ((p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (Gtilde.card : ℝ) ≤ (10 / 19 : ℝ) * (p : ℝ) ^ r := hG_pr
      _ ≤ ((3 : ℝ) / 4 * (4 / 5 : ℝ)) * (p : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (3 : ℝ) / 4 *
            (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGr_lb (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty] at hGne
    rw [hGne, Finset.card_empty, Nat.cast_zero]; positivity

/-- **Main Theorem for $p \equiv 1 \pmod 4$** (`main.tex` Theorem `thm:9.10`, lines 246–249):
there exist absolute constants $c_1, c_2 > 0$ such that for any prime $p \equiv 1 \pmod 4$,
$r \ge 1$, and $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ with $\delta_A \delta_B \ge 2 p^{-1}$,
at least $c_1 |G_r|$ rotations $g$ satisfy $|g A - B| \ge c_2 p^{2r}$. -/
theorem mattila_padic_mod_four_eq_one :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {p r : ℕ} [Fact p.Prime], p % 4 = 1 → 1 ≤ r →
        ∀ A B : Finset (Fin 2 → ZMod (p ^ r)),
          2 * (p : ℝ)⁻¹ ≤ density A * density B →
            c₁ * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
              ((Finset.univ.filter fun g :
                  Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
                c₂ * ((p ^ (2 * r) : ℕ) : ℝ) ≤ ((rotImage g A - B).card : ℝ)).card : ℝ) :=
  ⟨1 / 4, by norm_num, 1 / 20, by norm_num, fun hp4 hr A B hdens ↦
    mattila_padic_mod_four_eq_one_explicit hp4 hr A B hdens⟩

/-- **Density-condition comparison** (`main.tex` line 244): when $p \equiv 1 \pmod 4$, the
restriction-duality condition $\delta_A^{1/2} \delta_B \ge 2 p^{-1/2}$ is strictly stronger than
(implies) the Plancherel condition $\delta_A \delta_B \ge 2 p^{-1}$ of Theorem `thm:9.10`. -/
theorem density_mul_ge_of_sqrt_mul_ge {p r : ℕ} [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (h : 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ (density A) ^ ((1 : ℝ) / 2) * density B) :
    2 * (p : ℝ)⁻¹ ≤ density A * density B := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hA_nonneg : 0 ≤ (density A) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (density_nonneg A) _
  have hsqrtA : 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ (density A) ^ ((1 : ℝ) / 2) :=
    h.trans ((mul_le_mul_of_nonneg_left (density_le_one B) hA_nonneg).trans_eq (mul_one _))
  have hmul := mul_le_mul hsqrtA h (by positivity) hA_nonneg
  have hlhs : (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) * (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) =
      4 * (p : ℝ)⁻¹ := by
    calc (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) * (2 * (p : ℝ) ^ (-(1 : ℝ) / 2))
        = 4 * ((p : ℝ) ^ (-(1 : ℝ) / 2) * (p : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ = 4 * (p : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hp_pos, show (-(1 : ℝ) / 2) + (-(1 : ℝ) / 2) = -1 by ring]
      _ = 4 * (p : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  have hrhs : (density A) ^ ((1 : ℝ) / 2) * ((density A) ^ ((1 : ℝ) / 2) * density B) =
      density A * density B := by
    rw [← mul_assoc, ← Real.rpow_add_of_nonneg (density_nonneg A) (by norm_num) (by norm_num),
      show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rw [hlhs, hrhs] at hmul
  linarith [inv_pos.mpr hp_pos]

/-- **Cardinality-condition comparison** (`main.tex` line 754):
$|A|^{1/2} |B| \ge 2 p^{3r - 1/2}$ implies $|A| |B| \ge 2 p^{4r - 1}$. -/
theorem card_mul_ge_of_sqrt_mul_ge {p r : ℕ} [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (h : 2 * (p : ℝ) ^ (3 * (r : ℝ) - 1 / 2) ≤ (A.card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ)) :
    2 * (p : ℝ) ^ (4 * (r : ℝ) - 1) ≤ (A.card : ℝ) * (B.card : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hP2r_eq : ((p ^ (2 * r) : ℕ) : ℝ) = (p : ℝ) ^ (2 * (r : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hdens : 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ (density A) ^ ((1 : ℝ) / 2) * density B := by
    rw [density_def, density_def, hP2r_eq,
      Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hp_pos _).le,
      ← Real.rpow_mul hp_pos.le, show (2 * (r : ℝ)) * (1 / 2) = (r : ℝ) by ring,
      div_mul_div_comm, ← Real.rpow_add hp_pos, show (r : ℝ) + 2 * (r : ℝ) = 3 * (r : ℝ) by ring,
      le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
    calc 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) * (p : ℝ) ^ (3 * (r : ℝ))
        = 2 * ((p : ℝ) ^ (-(1 : ℝ) / 2) * (p : ℝ) ^ (3 * (r : ℝ))) := by ring
      _ = 2 * (p : ℝ) ^ (3 * (r : ℝ) - 1 / 2) := by
          rw [← Real.rpow_add hp_pos, show -(1 : ℝ) / 2 + 3 * (r : ℝ) = 3 * (r : ℝ) - 1 / 2 by ring]
      _ ≤ (A.card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) := h
  have hmul := density_mul_ge_of_sqrt_mul_ge A B hdens
  rw [density_def, density_def, hP2r_eq, div_mul_div_comm, ← Real.rpow_add hp_pos,
    show 2 * (r : ℝ) + 2 * (r : ℝ) = 4 * (r : ℝ) by ring,
    le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _)] at hmul
  calc 2 * (p : ℝ) ^ (4 * (r : ℝ) - 1)
      = 2 * ((p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (4 * (r : ℝ))) := by
          rw [← Real.rpow_add hp_pos, show (-1 : ℝ) + 4 * (r : ℝ) = 4 * (r : ℝ) - 1 by ring]
    _ = 2 * (p : ℝ)⁻¹ * (p : ℝ) ^ (4 * (r : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) := hmul

/-- **Strict separation of density conditions** (`main.tex` line 244): for every odd prime $p$ and
$r \ge 1$, there exist subsets $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ satisfying the
Plancherel condition $\delta_A \delta_B \ge 2 p^{-1}$ of Theorem `thm:9.10` while failing the
restriction-duality condition $\delta_A^{1/2} \delta_B \ge 2 p^{-1/2}$. -/
theorem exists_density_prod_ge_not_sqrt_mul_ge {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 1 ≤ r) :
    ∃ A B : Finset (Fin 2 → ZMod (p ^ r)),
      2 * (p : ℝ)⁻¹ ≤ density A * density B ∧
      (density A) ^ ((1 : ℝ) / 2) * density B < 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod (p ^ r))).card = p ^ (2 * r) := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
  have hpow : p ^ (2 * r) = p * p ^ (2 * r - 1) := by
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ, mul_comm]
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq
    (by rw [huniv, hpow]; exact Nat.mul_le_mul_right _ (by omega) :
      2 * p ^ (2 * r - 1) ≤ (Finset.univ : Finset (Fin 2 → ZMod (p ^ r))).card)
  have hp2r1_ne : (p : ℝ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  refine ⟨A, Finset.univ, ?_, ?_⟩
  · rw [density_univ, mul_one, density_def, hA_card, hpow]
    push_cast; rw [mul_div_mul_right _ _ hp2r1_ne, div_eq_mul_inv]
  · rw [density_univ, mul_one, density_def, hA_card, hpow]
    push_cast; rw [mul_div_mul_right _ _ hp2r1_ne, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (2 / (p : ℝ)) ^ 2 < (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, ← Real.rpow_mul_natCast hp_pos.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
      linarith [inv_pos.mpr hp_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

end MainTheorems

section BalancedCase

/-- The unit circle $\{(x_1, x_2) \in (\mathbb{Z}/p\mathbb{Z})^2 : x_1^2 + x_2^2 = 1\}$
modulo $p$. -/
def modPUnitCircle (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun y ↦ sqNorm y = 1

/-- Definitional expansion of `ZMod.modPUnitCircle`. -/
lemma modPUnitCircle_def (p : ℕ) [NeZero p] :
    modPUnitCircle p = Finset.univ.filter fun y ↦ sqNorm y = 1 := rfl

/-- Membership characterization for `ZMod.modPUnitCircle`. -/
@[simp, grind =]
theorem mem_modPUnitCircle_iff (p : ℕ) [NeZero p] (y : Fin 2 → ZMod p) :
    y ∈ modPUnitCircle p ↔ sqNorm y = 1 := by
  rw [modPUnitCircle_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

private lemma card_modPUnitCircle_eq_card_circleFinset (p : ℕ) [NeZero p] :
    #(modPUnitCircle p) = #(circleFinset p 1 1) := by
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  refine Finset.card_bij (fun y _ i ↦ e.symm (y i))
    (fun y hy ↦ by
      rw [mem_modPUnitCircle_iff, sqNorm_apply] at hy
      rw [mem_circleFinset_iff, sqNorm_apply]
      simp only [← map_pow, ← map_add, hy, map_one])
    (fun _ _ _ _ heq ↦ funext fun i ↦ e.symm.injective (congrFun heq i))
    (fun x hx ↦ ?_)
  rw [mem_circleFinset_iff, sqNorm_apply] at hx
  refine ⟨fun i ↦ e (x i), (mem_modPUnitCircle_iff p _).mpr ?_, by ext i; simp⟩
  rw [sqNorm_apply]; simp only [← map_pow, ← map_add, hx, map_one]

/-- Exact cardinality $|C_{1, p}| = p + 1$ for primes $p \equiv 3 \pmod 4$. -/
theorem card_modPUnitCircle_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    #(modPUnitCircle p) = p + 1 := by
  rw [card_modPUnitCircle_eq_card_circleFinset, ← card_so2_eq_card_circleFinset,
    card_so2_prime_pow_of_mod_four_eq_three hp4 le_rfl, Nat.sub_self, pow_zero, one_mul]

/-- Exact cardinality $|C_{1, p}| = p - 1$ for primes $p \equiv 1 \pmod 4$. -/
theorem card_modPUnitCircle_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    #(modPUnitCircle p) = p - 1 := by
  rw [card_modPUnitCircle_eq_card_circleFinset, ← card_so2_eq_card_circleFinset,
    card_so2_prime_pow_of_mod_four_eq_one hp4 le_rfl, Nat.sub_self, pow_zero, one_mul]

/-- For every odd prime $p$, $p - 1 \le |C_{1, p}| \le p + 1$. -/
theorem card_modPUnitCircle_bounds {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p - 1 ≤ #(modPUnitCircle p) ∧ #(modPUnitCircle p) ≤ p + 1 := by
  rcases mod_four_eq_one_or_three Fact.out hp2 with h1 | h3
  · rw [card_modPUnitCircle_of_mod_four_eq_one h1]; omega
  · rw [card_modPUnitCircle_of_mod_four_eq_three h3]; omega

/-- The lifted set $X + Y = \{\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2 :
(\mathbf{x} \bmod p) \in Y\}$ for $Y \subseteq (\mathbb{Z}/p\mathbb{Z})^2$. -/
def balancedCircleLift (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (Y : Finset (Fin 2 → ZMod p)) : Finset (Fin 2 → ZMod (p ^ r)) :=
  Finset.univ.filter fun x ↦ modPProj p r hr x ∈ Y

/-- Definitional expansion of `ZMod.balancedCircleLift`. -/
lemma balancedCircleLift_def (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (Y : Finset (Fin 2 → ZMod p)) :
    balancedCircleLift p r hr Y = Finset.univ.filter fun x ↦ modPProj p r hr x ∈ Y := rfl

/-- Membership characterization for `ZMod.balancedCircleLift`. -/
@[simp, grind =]
theorem mem_balancedCircleLift_iff (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (Y : Finset (Fin 2 → ZMod p)) (x : Fin 2 → ZMod (p ^ r)) :
    x ∈ balancedCircleLift p r hr Y ↔ modPProj p r hr x ∈ Y := by
  rw [balancedCircleLift_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Identification of `ZMod.balancedCircleLift p r hr Y` as a disjoint union of cosets of $X$
indexed by $Y$ (matching $A = B = X + Y$). -/
theorem balancedCircleLift_eq_cosetSum (p r : ℕ) [NeZero p] (hr : 1 ≤ r)
    (Y : Finset (Fin 2 → ZMod p)) :
    balancedCircleLift p r hr Y =
      Y.biUnion fun y ↦ cosetShift p r hr fun i ↦ ((y i).val : ZMod (p ^ r)) := by
  ext x
  rw [mem_balancedCircleLift_iff, Finset.mem_biUnion]
  have hproj : ∀ y : Fin 2 → ZMod p,
      modPProj p r hr (fun i ↦ ((y i).val : ZMod (p ^ r))) = y := fun y ↦ by
    ext i; rw [modPProj_apply, map_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun hx ↦ ⟨modPProj p r hr x, hx, ?_⟩, fun ⟨y, hy, hx⟩ ↦ ?_⟩
  · rw [cosetShift_eq_filter_modPProj, Finset.mem_filter, hproj]; exact ⟨Finset.mem_univ _, rfl⟩
  · rw [cosetShift_eq_filter_modPProj, Finset.mem_filter, hproj] at hx; rwa [hx.2]

/-- **Balanced circle-lift example** (`main.tex` line 250): for an odd prime $p$, $r \ge 1$,
and $Y \subseteq C_{1, p}$, setting $A = B = X + Y$ gives $|Y| \le p + 1$,
$\|\mathbf{x} \bmod p\| = 1$ for all $\mathbf{x} \in A$, $|A| = |Y| p^{2r - 2}$, and
$|g A - A| \le |Y|^2 p^{2r - 2}$ for every $g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem balanced_circle_lift_example {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 1 ≤ r)
    {Y : Finset (Fin 2 → ZMod p)} (hY : Y ⊆ modPUnitCircle p) :
    let A := balancedCircleLift p r hr Y
    Y.card ≤ p + 1 ∧
      (∀ x ∈ A, sqNorm (modPProj p r hr x) = 1) ∧
      A.card = Y.card * p ^ (2 * r - 2) ∧
      ∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        #(rotImage g A - A) ≤ Y.card ^ 2 * p ^ (2 * r - 2) := by
  intro A
  let lift : (Fin 2 → ZMod p) → (Fin 2 → ZMod (p ^ r)) := fun y i ↦ ((y i).val : ZMod (p ^ r))
  have hproj : ∀ y : Fin 2 → ZMod p, modPProj p r hr (lift y) = y := fun y ↦ by
    ext i; rw [modPProj_apply, map_natCast, ZMod.natCast_zmod_val]
  have hlift_inj : Function.Injective lift := fun y₁ y₂ h ↦ by
    have h' := congrArg (modPProj p r hr) h; rwa [hproj, hproj] at h'
  have hA_eq : A = (Y.image lift).biUnion (cosetShift p r hr) := by
    ext x
    simp only [A, balancedCircleLift_eq_cosetSum, Finset.mem_biUnion, Finset.mem_image,
      exists_exists_and_eq_and]
    rfl
  have hU_card : (Y.image lift).card = Y.card := Finset.card_image_of_injective Y hlift_inj
  have hU_disj : (Y.image lift : Set (Fin 2 → ZMod (p ^ r))).PairwiseDisjoint
      (cosetShift p r hr) := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]; rw [disjoint_cosetShift_iff]
    rcases Finset.mem_image.mp hu₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨y₂, _, rfl⟩
    rw [hproj, hproj]; exact fun heq ↦ hne (congrArg lift heq)
  obtain ⟨hAc, _, _, hdiff⟩ :=
    example_one_three_of_cosetUnion hr hU_card hU_card hU_disj hU_disj hA_eq hA_eq
  refine ⟨(Finset.card_le_card hY).trans (card_modPUnitCircle_bounds hp2).2,
    fun x hx ↦ (mem_modPUnitCircle_iff p _).mp (hY ((mem_balancedCircleLift_iff p r hr Y x).mp hx)),
    hAc, by simpa [sq] using hdiff⟩

/-- **Sublinear balanced circle-lift sharpness**: for any odd prime $p$, $r \ge 1$, and
$k \le p - 1$, choosing $Y \subseteq C_{1, p}$ of cardinality $k$ produces $A = X + Y$ with
$\delta_A = k / p^2$ and $|g A - A| \le (k / p)^2 p^{2r}$ for all
$g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem exists_balanced_circle_lift_sublinear {p r k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 1 ≤ r) (hk : k ≤ p - 1) :
    ∃ Y : Finset (Fin 2 → ZMod p),
      Y ⊆ modPUnitCircle p ∧ Y.card = k ∧
      let A := balancedCircleLift p r hr Y
      density A = (k : ℝ) / ((p ^ 2 : ℕ) : ℝ) ∧
      ∀ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        (#(rotImage g A - A) : ℝ) ≤ ((k : ℝ) / (p : ℝ)) ^ 2 * ((p ^ (2 * r) : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨Y, hY_sub, hY_card⟩ :=
    Finset.exists_subset_card_eq (hk.trans (card_modPUnitCircle_bounds hp2).1)
  obtain ⟨_, _, hAc, hdiff⟩ := balanced_circle_lift_example hp2 hr hY_sub
  have hpow2r : p ^ (2 * r) = p ^ 2 * p ^ (2 * r - 2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hp2r2_ne : (p : ℝ) ^ (2 * r - 2) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  refine ⟨Y, hY_sub, hY_card, ?_, fun g ↦ ?_⟩
  · rw [density_def, hAc, hY_card, hpow2r]; push_cast
    exact mul_div_mul_right _ _ hp2r2_ne
  · calc (#(rotImage g (balancedCircleLift p r hr Y) - balancedCircleLift p r hr Y) : ℝ)
        ≤ ((Y.card ^ 2 * p ^ (2 * r - 2) : ℕ) : ℝ) := by exact_mod_cast hdiff g
      _ = ((k : ℝ) / (p : ℝ)) ^ 2 * ((p ^ (2 * r) : ℕ) : ℝ) := by
          rw [hY_card, hpow2r]; push_cast; field_simp [hp_pos.ne']

/-- **Balanced $p$-adic Mattila Conjecture** (`main.tex`, Conjecture, lines 251–254): there exist
absolute positive constants $C_0, c_1, c_2 > 0$ such that for every odd prime $p$, $r \ge 1$, and
$A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ with $\delta_A = \delta_B \ge C_0 p^{-1}$, at least
$c_1 |G_r|$ rotations $g \in \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$ satisfy
$|g A - B| \ge c_2 p^{2r}$. -/
def BalancedMattilaPadicConjecture : Prop :=
  ∃ C₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
    ∀ {p r : ℕ} [Fact p.Prime], p ≠ 2 → 1 ≤ r →
      ∀ A B : Finset (Fin 2 → ZMod (p ^ r)),
        density A = density B → C₀ * (p : ℝ)⁻¹ ≤ density A →
          c₁ * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
            ((Finset.univ.filter fun g :
                Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
              c₂ * ((p ^ (2 * r) : ℕ) : ℝ) ≤ ((rotImage g A - B).card : ℝ)).card : ℝ)

/-- Definitional equivalence for `ZMod.BalancedMattilaPadicConjecture`. -/
theorem balancedMattilaPadicConjecture_def :
    BalancedMattilaPadicConjecture ↔
      ∃ C₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
        ∀ {p r : ℕ} [Fact p.Prime], p ≠ 2 → 1 ≤ r →
          ∀ A B : Finset (Fin 2 → ZMod (p ^ r)),
            density A = density B → C₀ * (p : ℝ)⁻¹ ≤ density A →
              c₁ * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
                ((Finset.univ.filter fun g :
                    Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
                  c₂ * ((p ^ (2 * r) : ℕ) : ℝ) ≤
                    ((rotImage g A - B).card : ℝ)).card : ℝ) :=
  Iff.rfl

/-- **Unconditional partial case of `ZMod.BalancedMattilaPadicConjecture`**: for every odd prime
$p$, $r \ge 1$, and balanced subsets $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$ with
$\delta_A = \delta_B \ge 2 p^{-1/2}$, at least $\frac{1}{12} |G_r|$ rotations $g$ satisfy
$|g A - B| \ge \frac{1}{20} p^{2r}$. -/
theorem balanced_mattila_of_sqrt_inv_le_density {p r : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (heq : density A = density B)
    (hdens : 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ density A) :
    ((1 : ℝ) / 12) * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
      ((Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
        ((1 : ℝ) / 20) * ((p ^ (2 * r) : ℕ) : ℝ) ≤
          ((rotImage g A - B).card : ℝ)).card : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rcases mod_four_eq_one_or_three hp hp2 with hp1 | hp3
  · have hprod : 2 * (p : ℝ)⁻¹ ≤ density A * density B := by
      rw [← heq]
      have hsq := pow_le_pow_left₀ (by positivity) hdens 2
      have hl : (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 4 * (p : ℝ)⁻¹ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hp_pos.le,
          show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; ring
      rw [hl, sq] at hsq; linarith [inv_pos.mpr hp_pos]
    have hle : ((1 : ℝ) / 12) *
          (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) ≤
        ((1 : ℝ) / 4) *
          (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) := by
      gcongr; norm_num
    exact hle.trans (mattila_padic_mod_four_eq_one_explicit hp1 hr A B hprod)
  · have hprod : 2 * (p : ℝ)⁻¹ ≤ (density A) ^ ((1 : ℝ) / 2) * density B := by
      rw [← heq]
      have h12 : (density A) ^ ((1 : ℝ) / 2) * density A = (density A) ^ ((3 : ℝ) / 2) := by
        nth_rw 2 [← Real.rpow_one (density A)]
        rw [← Real.rpow_add_of_nonneg (density_nonneg A) (by norm_num) (by norm_num)]
        congr 1; norm_num
      have hrpow := Real.rpow_le_rpow (by positivity) hdens (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hl : (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) =
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (p : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le]
        congr 2; ring
      have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hp_ge : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by norm_num)
      rw [h12]
      calc 2 * (p : ℝ)⁻¹ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (p : ℝ) ^ (-(3 : ℝ) / 4) :=
            mul_le_mul h2_ge hp_ge (by positivity) (by positivity)
        _ = (2 * (p : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) := hl.symm
        _ ≤ (density A) ^ ((3 : ℝ) / 2) := hrpow
    exact mattila_padic_mod_four_eq_three_explicit hp3 hr A B hprod

end BalancedCase

section NonVacuityWitnesses

/-- Concrete non-vacuous $r = 2$ proper-subset witness for Theorem `thm:9.9` at $p = 3$:
there exist nonempty proper subsets $A, B \subsetneq (\mathbb{Z}/9\mathbb{Z})^2$ with
$|A| = 49$ and $|B| = 72$ satisfying $\delta_A^{1/2} \delta_B = \frac{56}{81} \ge \frac{2}{3}$
(while $\delta_A \delta_B = \frac{3528}{6561} < \frac{2}{3}$), and therefore at least
$\frac{1}{12} |G_2| = 1$ rotation $g$ satisfies $|g A - B| \ge \frac{81}{20}$. -/
theorem mattila_padic_mod_four_eq_three_r2_witness :
    ∃ A B : Finset (Fin 2 → ZMod (3 ^ 2)),
      A.Nonempty ∧ B.Nonempty ∧ A ⊂ Finset.univ ∧ B ⊂ Finset.univ ∧
      A.card = 49 ∧ B.card = 72 ∧
      2 * (3 : ℝ)⁻¹ ≤ (density A) ^ ((1 : ℝ) / 2) * density B ∧
      density A * density B < 2 * (3 : ℝ)⁻¹ ∧
      ((1 : ℝ) / 12) * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (3 ^ 2))) : ℝ) ≤
        ((Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (3 ^ 2)) ↦
          ((1 : ℝ) / 20) * ((3 ^ (2 * 2) : ℕ) : ℝ) ≤
            ((rotImage g A - B).card : ℝ)).card : ℝ) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod (3 ^ 2))).card = 81 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq (by rw [huniv]; decide : 49 ≤ _)
  obtain ⟨B, _, hB_card⟩ := Finset.exists_subset_card_eq (by rw [huniv]; decide : 72 ≤ _)
  have hA_ssub : A ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, fun h ↦ by
      rw [h, huniv] at hA_card; omega⟩
  have hB_ssub : B ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B, fun h ↦ by
      rw [h, huniv] at hB_card; omega⟩
  have hdensA : density A = (49 : ℝ) / 81 := by rw [density_def, hA_card]; norm_num
  have hdensB : density B = (72 : ℝ) / 81 := by rw [density_def, hB_card]; norm_num
  have hsqrtA : (density A) ^ ((1 : ℝ) / 2) = 7 / 9 := by
    rw [hdensA, show (49 : ℝ) / 81 = (7 / 9) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (7 / 9 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hdens_ge : 2 * (3 : ℝ)⁻¹ ≤ (density A) ^ ((1 : ℝ) / 2) * density B := by
    rw [hsqrtA, hdensB]; norm_num
  have hprod_lt : density A * density B < 2 * (3 : ℝ)⁻¹ := by
    rw [hdensA, hdensB]; norm_num
  exact ⟨A, B, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hA_ssub, hB_ssub,
    hA_card, hB_card, hdens_ge, hprod_lt,
    @mattila_padic_mod_four_eq_three_explicit 3 2 hp3 rfl (by decide) A B hdens_ge⟩

/-- Concrete non-vacuous $r = 2$ proper-subset witness for Theorem `thm:9.10` at $p = 5$:
there exist nonempty balanced proper subsets $A, B \subsetneq (\mathbb{Z}/25\mathbb{Z})^2$ with
$|A| = |B| = 400$ satisfying $\delta_A \delta_B = \frac{256}{625} \ge \frac{2}{5}$
(while $\delta_A^{1/2} \delta_B < 2 \cdot 5^{-1/2}$), and therefore at least
$\frac{1}{4} |G_2| = 5$ rotations $g$ satisfy $|g A - B| \ge \frac{125}{4}$. -/
theorem mattila_padic_mod_four_eq_one_r2_witness :
    ∃ A B : Finset (Fin 2 → ZMod (5 ^ 2)),
      A.Nonempty ∧ B.Nonempty ∧ A ⊂ Finset.univ ∧ B ⊂ Finset.univ ∧
      A.card = 400 ∧ B.card = 400 ∧ density A = density B ∧
      2 * (5 : ℝ)⁻¹ ≤ density A * density B ∧
      (density A) ^ ((1 : ℝ) / 2) * density B < 2 * (5 : ℝ) ^ (-(1 : ℝ) / 2) ∧
      ((1 : ℝ) / 4) * (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (5 ^ 2))) : ℝ) ≤
        ((Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (5 ^ 2)) ↦
          ((1 : ℝ) / 20) * ((5 ^ (2 * 2) : ℕ) : ℝ) ≤
            ((rotImage g A - B).card : ℝ)).card : ℝ) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod (5 ^ 2))).card = 625 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq (by rw [huniv]; decide : 400 ≤ _)
  have hA_ssub : A ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, fun h ↦ by
      rw [h, huniv] at hA_card; omega⟩
  have hdensA : density A = (16 : ℝ) / 25 := by rw [density_def, hA_card]; norm_num
  have hsqrtA : (density A) ^ ((1 : ℝ) / 2) = 4 / 5 := by
    rw [hdensA, show (16 : ℝ) / 25 = (4 / 5) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (4 / 5 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hprod_ge : 2 * (5 : ℝ)⁻¹ ≤ density A * density A := by rw [hdensA]; norm_num
  have hsqrt_lt : (density A) ^ ((1 : ℝ) / 2) * density A < 2 * (5 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hsqrtA, hdensA]
    have hsq : ((4 / 5 : ℝ) * (16 / 25 : ℝ)) ^ 2 < (2 * (5 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 := by
      conv_rhs =>
        rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
          show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact ⟨A, A, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hA_ssub, hA_ssub,
    hA_card, hA_card, rfl, hprod_ge, hsqrt_lt,
    @mattila_padic_mod_four_eq_one_explicit 5 2 hp5 rfl (by decide) A A hprod_ge⟩

end NonVacuityWitnesses

end ZMod
