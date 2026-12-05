module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08251.Defs

/-!
# Paperfolding Subspace Lifts and Multidimensional Hénon-Type Homeomorphisms

This module formalizes the orthogonal subspace paperfolding lifts in $\mathbb{R}^4$ and the
multidimensional Hénon-type maps $f_{\mathrm{I}}$, $f_{\mathrm{II}}$, $f_{\mathrm{III}}$, $F$, and
$f_{\mathrm{IV}}$ together with their explicit algebraic inverses, compound factorizations, and
`Homeomorph` bundles from Jizhou Li, Keisuke Fujioka, and Akira Shudo, *Paperfolding Structures as
Templates for Horseshoes in Multidimensional Hénon Maps* (`arXiv:2509.08251v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.liftXZ`, `Papers.arxiv_2509_08251.liftYW`,
  `Papers.arxiv_2509_08251.prodXZYW`, `Papers.arxiv_2509_08251.liftYW_comp_liftXZ_eq_prodXZYW`,
  `Papers.arxiv_2509_08251.liftYW_comp_liftXZ_comm`: direct-product decomposition and
  commutativity of orthogonal two-dimensional paperfolding operations in $\mathbb{R}^4$.
* `Papers.arxiv_2509_08251.henon2D`, `Papers.arxiv_2509_08251.henon2DHomeomorph`: classical
  two-dimensional Hénon map and its bundled homeomorphism.
* `Papers.arxiv_2509_08251.henonMapI`, `Papers.arxiv_2509_08251.henonMapIHomeomorph`:
  three-dimensional singly folded Hénon-type map $f_{\mathrm{I}}$.
* `Papers.arxiv_2509_08251.henonMapII`, `Papers.arxiv_2509_08251.henonMapII_eq_comp`,
  `Papers.arxiv_2509_08251.henonMapIIHomeomorph`: three-dimensional doubly folded Hénon-type map
  $f_{\mathrm{II}} = f''_{\mathrm{I}} \circ f'_{\mathrm{I}}$ and its quartic inverse.
* `Papers.arxiv_2509_08251.henonMapIII`, `Papers.arxiv_2509_08251.henonMapIIIHomeomorph`,
  `Papers.arxiv_2509_08251.typeBCoordHomeomorph`,
  `Papers.arxiv_2509_08251.henonMapIIITransformed`,
  `Papers.arxiv_2509_08251.typeBCoord_semiconj_henonMapIII`: four-dimensional coupled symplectic
  Hénon map $f_{\mathrm{III}}$ and its Type-B transformed conjugate $F$.
* `Papers.arxiv_2509_08251.henonMapIV`, `Papers.arxiv_2509_08251.henonMapIV_eq_comp`,
  `Papers.arxiv_2509_08251.henonMapIVHomeomorph`: four-dimensional triply folded Hénon-type map
  $f_{\mathrm{IV}} = f_3 \circ f_2 \circ f_1$ and its explicit octic inverse.

## Source correspondence

* Direct-product paperfolding identities: `Paperfolding.tex:381-405`.
* Maps $f_{\mathrm{I}}$, $f_{\mathrm{II}}$, $f_{\mathrm{III}}$, $F$, and $f_{\mathrm{IV}}$:
  `Paperfolding.tex:475-600`, `791-830`, `1078-1138`, `1338-1433`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_08251

/-! ### Four-Dimensional Direct-Product Paperfolding Lifts -/

/-- Lift of a planar $(x, z)$-transformation $F_{xz} : \mathbb{R}^2 \to \mathbb{R}^2$ to
$\mathbb{R}^4$ acting as $F_{xz} \times \mathrm{Id}_{(y, w)}$. -/
noncomputable def liftXZ (Fxz : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let q := Fxz (vec2 (p 0) (p 2))
  vec4 (q 0) (p 1) (q 1) (p 3)

@[simp]
theorem liftXZ_apply (Fxz : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y z w : ℝ) :
    liftXZ Fxz (vec4 x y z w) =
      vec4 (Fxz (vec2 x z) 0) y (Fxz (vec2 x z) 1) w := by
  simp [liftXZ]

/-- Lift of a planar $(y, w)$-transformation $F_{yw} : \mathbb{R}^2 \to \mathbb{R}^2$ to
$\mathbb{R}^4$ acting as $\mathrm{Id}_{(x, z)} \times F_{yw}$. -/
noncomputable def liftYW (Fyw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let q := Fyw (vec2 (p 1) (p 3))
  vec4 (p 0) (q 0) (p 2) (q 1)

@[simp]
theorem liftYW_apply (Fyw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y z w : ℝ) :
    liftYW Fyw (vec4 x y z w) =
      vec4 x (Fyw (vec2 y w) 0) z (Fyw (vec2 y w) 1) := by
  simp [liftYW]

/-- Direct product $F_{xz} \times F_{yw}$ on $\mathbb{R}^4$ acting independently on $(x, z)$ and
$(y, w)$. -/
noncomputable def prodXZYW
    (Fxz Fyw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let qxz := Fxz (vec2 (p 0) (p 2))
  let qyw := Fyw (vec2 (p 1) (p 3))
  vec4 (qxz 0) (qyw 0) (qxz 1) (qyw 1)

@[simp]
theorem prodXZYW_apply (Fxz Fyw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y z w : ℝ) :
    prodXZYW Fxz Fyw (vec4 x y z w) =
      vec4 (Fxz (vec2 x z) 0) (Fyw (vec2 y w) 0) (Fxz (vec2 x z) 1) (Fyw (vec2 y w) 1) := by
  simp [prodXZYW]

/-- Direct-product decomposition $(\mathrm{Id}_{(x,z)} \times F_{yw}) \circ (F_{xz} \times
\mathrm{Id}_{(y,w)}) = F_{xz} \times F_{yw}$. -/
theorem liftYW_comp_liftXZ_eq_prodXZYW
    (Fxz Fyw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    liftYW Fyw ∘ liftXZ Fxz = prodXZYW Fxz Fyw := by
  funext p
  refine ext_fin4 ?_ ?_ ?_ ?_ <;> simp [liftYW, liftXZ, prodXZYW]

/-- Commutativity of orthogonal paperfolding lifts in $\mathbb{R}^4$:
$(\mathrm{Id}_{(x,z)} \times F_{yw}) \circ (F_{xz} \times \mathrm{Id}_{(y,w)}) =
(F_{xz} \times \mathrm{Id}_{(y,w)}) \circ (\mathrm{Id}_{(x,z)} \times F_{yw})$. -/
theorem liftYW_comp_liftXZ_comm
    (Fxz Fyw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    liftYW Fyw ∘ liftXZ Fxz = liftXZ Fxz ∘ liftYW Fyw := by
  funext p
  refine ext_fin4 ?_ ?_ ?_ ?_ <;> simp [liftYW, liftXZ]

/-! ### Multidimensional Hénon-Type Maps and Explicit Homeomorphisms -/

/-- Classical area-preserving two-dimensional Hénon map $(x, z) \mapsto (a_0 - x^2 - z, x)$. -/
noncomputable def henon2D (a₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (a₀ - p 0 ^ 2 - p 1) (p 0)

@[simp]
theorem henon2D_apply (a₀ x z : ℝ) :
    henon2D a₀ (vec2 x z) = vec2 (a₀ - x ^ 2 - z) x := by
  simp [henon2D]

/-- Inverse of the classical two-dimensional Hénon map: $(x, z) \mapsto (z, a_0 - z^2 - x)$. -/
noncomputable def henon2DInv (a₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (p 1) (a₀ - p 1 ^ 2 - p 0)

@[simp]
theorem henon2DInv_apply (a₀ x z : ℝ) :
    henon2DInv a₀ (vec2 x z) = vec2 z (a₀ - z ^ 2 - x) := by
  simp [henon2DInv]

/-- Bundled homeomorphism of $\mathbb{R}^2$ induced by `henon2D`. -/
noncomputable def henon2DHomeomorph (a₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := henon2D a₀
  invFun := henon2DInv a₀
  left_inv p := ext_fin2 (by simp [henon2D, henon2DInv]) (by simp [henon2D, henon2DInv])
  right_inv p := ext_fin2 (by simp [henon2D, henon2DInv]) (by simp [henon2D, henon2DInv])
  continuous_toFun := by
    have c0 := continuous_coord (d := 2) 0
    have c1 := continuous_coord (d := 2) 1
    exact continuous_vec2 ((continuous_const.sub (c0.pow 2)).sub c1) c0
  continuous_invFun := by
    have c0 := continuous_coord (d := 2) 0
    have c1 := continuous_coord (d := 2) 1
    exact continuous_vec2 c1 ((continuous_const.sub (c1.pow 2)).sub c0)

@[simp]
theorem coe_henon2DHomeomorph (a₀ : ℝ) : (henon2DHomeomorph a₀ : _ → _) = henon2D a₀ := by rfl

@[simp]
theorem coe_henon2DHomeomorph_symm (a₀ : ℝ) :
    ((henon2DHomeomorph a₀).symm : _ → _) = henon2DInv a₀ := by rfl

/-- Three-dimensional singly folded Hénon-type map $f_{\mathrm{I}}(x, y, z) =
(a_0 - x^2 - z, b y, x)$. -/
noncomputable def henonMapI (a₀ b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (a₀ - p 0 ^ 2 - p 2) (b * p 1) (p 0)

@[simp]
theorem henonMapI_apply (a₀ b x y z : ℝ) :
    henonMapI a₀ b (vec3 x y z) = vec3 (a₀ - x ^ 2 - z) (b * y) x := by
  simp [henonMapI]

/-- Inverse of $f_{\mathrm{I}}$ when $b \neq 0$: $(x, y, z) \mapsto (z, y / b, a_0 - z^2 - x)$. -/
noncomputable def henonMapIInv (a₀ b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (p 2) (p 1 / b) (a₀ - p 2 ^ 2 - p 0)

@[simp]
theorem henonMapIInv_apply (a₀ b x y z : ℝ) :
    henonMapIInv a₀ b (vec3 x y z) = vec3 z (y / b) (a₀ - z ^ 2 - x) := by
  simp [henonMapIInv]

/-- Bundled homeomorphism of $\mathbb{R}^3$ induced by $f_{\mathrm{I}}$ for $b \neq 0$. -/
noncomputable def henonMapIHomeomorph (a₀ b : ℝ) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := henonMapI a₀ b
  invFun := henonMapIInv a₀ b
  left_inv p := ext_fin3 (by simp [henonMapI, henonMapIInv])
    (by simp [henonMapI, henonMapIInv, hb]) (by simp [henonMapI, henonMapIInv])
  right_inv p := ext_fin3 (by simp [henonMapI, henonMapIInv])
    (by simp [henonMapI, henonMapIInv, mul_div_cancel₀ _ hb])
    (by simp [henonMapI, henonMapIInv])
  continuous_toFun := by
    have c0 := continuous_coord (d := 3) 0
    have c1 := continuous_coord (d := 3) 1
    have c2 := continuous_coord (d := 3) 2
    exact continuous_vec3 ((continuous_const.sub (c0.pow 2)).sub c2)
      (continuous_const.mul c1) c0
  continuous_invFun := by
    have c0 := continuous_coord (d := 3) 0
    have c1 := continuous_coord (d := 3) 1
    have c2 := continuous_coord (d := 3) 2
    exact continuous_vec3 c2 (c1.div_const b)
      ((continuous_const.sub (c2.pow 2)).sub c0)

@[simp]
theorem coe_henonMapIHomeomorph (a₀ b : ℝ) (hb : b ≠ 0) :
    (henonMapIHomeomorph a₀ b hb : _ → _) = henonMapI a₀ b := by rfl

@[simp]
theorem coe_henonMapIHomeomorph_symm (a₀ b : ℝ) (hb : b ≠ 0) :
    ((henonMapIHomeomorph a₀ b hb).symm : _ → _) = henonMapIInv a₀ b := by rfl

/-- First factor $f'_{\mathrm{I}}(x, y, z) = (a_0 - x^2 - z, y, x)$ of $f_{\mathrm{II}}$. -/
noncomputable def henonMapIPrime (a₀ : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  henonMapI a₀ 1

@[simp]
theorem henonMapIPrime_apply (a₀ x y z : ℝ) :
    henonMapIPrime a₀ (vec3 x y z) = vec3 (a₀ - x ^ 2 - z) y x := by
  simp [henonMapIPrime]

/-- Second factor $f''_{\mathrm{I}}(x', y', z') = (x', a_1 - (y')^2 - z', y')$ of
$f_{\mathrm{II}}$. -/
noncomputable def henonMapIDoublePrime (a₁ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (p 0) (a₁ - p 1 ^ 2 - p 2) (p 1)

@[simp]
theorem henonMapIDoublePrime_apply (a₁ x y z : ℝ) :
    henonMapIDoublePrime a₁ (vec3 x y z) = vec3 x (a₁ - y ^ 2 - z) y := by
  simp [henonMapIDoublePrime]

/-- Three-dimensional doubly folded Hénon-type map $f_{\mathrm{II}}(x, y, z) =
(a_0 - x^2 - z, a_1 - y^2 - x, y)$. -/
noncomputable def henonMapII (a₀ a₁ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (a₀ - p 0 ^ 2 - p 2) (a₁ - p 1 ^ 2 - p 0) (p 1)

@[simp]
theorem henonMapII_apply (a₀ a₁ x y z : ℝ) :
    henonMapII a₀ a₁ (vec3 x y z) = vec3 (a₀ - x ^ 2 - z) (a₁ - y ^ 2 - x) y := by
  simp [henonMapII]

/-- Compound factorization $f_{\mathrm{II}} = f''_{\mathrm{I}} \circ f'_{\mathrm{I}}$. -/
theorem henonMapII_eq_comp (a₀ a₁ : ℝ) :
    henonMapII a₀ a₁ = henonMapIDoublePrime a₁ ∘ henonMapIPrime a₀ := by
  funext p
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp [henonMapII, henonMapIDoublePrime, henonMapIPrime, henonMapI]

/-- Quartic inverse $f_{\mathrm{II}}^{-1}(x, y, z)$ of the 3D doubly folded Hénon map. -/
noncomputable def henonMapIIInv (a₀ a₁ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (-p 1 - p 2 ^ 2 + a₁) (p 2)
    (-p 0 - p 1 ^ 2 - 2 * p 1 * p 2 ^ 2 - p 2 ^ 4 + a₀ + 2 * a₁ * p 1 + 2 * a₁ * p 2 ^ 2 -
      a₁ ^ 2)

@[simp]
theorem henonMapIIInv_apply (a₀ a₁ x y z : ℝ) :
    henonMapIIInv a₀ a₁ (vec3 x y z) =
      vec3 (-y - z ^ 2 + a₁) z
        (-x - y ^ 2 - 2 * y * z ^ 2 - z ^ 4 + a₀ + 2 * a₁ * y + 2 * a₁ * z ^ 2 - a₁ ^ 2) := by
  simp [henonMapIIInv]

/-- Bundled homeomorphism of $\mathbb{R}^3$ induced by $f_{\mathrm{II}}$. -/
noncomputable def henonMapIIHomeomorph (a₀ a₁ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := henonMapII a₀ a₁
  invFun := henonMapIIInv a₀ a₁
  left_inv p := by
    refine ext_fin3 ?_ ?_ ?_
    · simp only [henonMapII, henonMapIIInv, vec3_zero, vec3_one, vec3_two]; ring
    · simp [henonMapII, henonMapIIInv]
    · simp only [henonMapII, henonMapIIInv, vec3_zero, vec3_one, vec3_two]; ring
  right_inv p := by
    refine ext_fin3 ?_ ?_ ?_
    · simp only [henonMapII, henonMapIIInv, vec3_zero, vec3_one, vec3_two]; ring
    · simp only [henonMapII, henonMapIIInv, vec3_zero, vec3_one, vec3_two]; ring
    · simp [henonMapII, henonMapIIInv]
  continuous_toFun := by
    have c0 := continuous_coord (d := 3) 0
    have c1 := continuous_coord (d := 3) 1
    have c2 := continuous_coord (d := 3) 2
    exact continuous_vec3 ((continuous_const.sub (c0.pow 2)).sub c2)
      ((continuous_const.sub (c1.pow 2)).sub c0) c1
  continuous_invFun := by
    have cx := continuous_coord (d := 3) 0
    have cy := continuous_coord (d := 3) 1
    have cz := continuous_coord (d := 3) 2
    exact continuous_vec3 ((cy.neg.sub (cz.pow 2)).add continuous_const) cz
      (((((((cx.neg.sub (cy.pow 2)).sub ((continuous_const.mul cy).mul (cz.pow 2))).sub
        (cz.pow 4)).add continuous_const).add (continuous_const.mul cy)).add
        (continuous_const.mul (cz.pow 2))).sub continuous_const)

@[simp]
theorem coe_henonMapIIHomeomorph (a₀ a₁ : ℝ) :
    (henonMapIIHomeomorph a₀ a₁ : _ → _) = henonMapII a₀ a₁ := by rfl

@[simp]
theorem coe_henonMapIIHomeomorph_symm (a₀ a₁ : ℝ) :
    ((henonMapIIHomeomorph a₀ a₁).symm : _ → _) = henonMapIIInv a₀ a₁ := by rfl

/-- Four-dimensional linearly coupled symplectic Hénon-type map $f_{\mathrm{III}}$. -/
noncomputable def henonMapIII (a₀ a₁ c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (a₀ - p 0 ^ 2 - p 2 + c * (p 0 - p 1))
    (a₁ - p 1 ^ 2 - p 3 - c * (p 0 - p 1)) (p 0) (p 1)

@[simp]
theorem henonMapIII_apply (a₀ a₁ c x y z w : ℝ) :
    henonMapIII a₀ a₁ c (vec4 x y z w) =
      vec4 (a₀ - x ^ 2 - z + c * (x - y)) (a₁ - y ^ 2 - w - c * (x - y)) x y := by
  simp [henonMapIII]

/-- At zero coupling $c = 0$, $f_{\mathrm{III}}$ equals the direct product of two 2D Hénon maps in
the $(x, z)$- and $(y, w)$-subspaces. -/
theorem henonMapIII_zero_eq_prodXZYW (a₀ a₁ : ℝ) :
    henonMapIII a₀ a₁ 0 = prodXZYW (henon2D a₀) (henon2D a₁) := by
  funext p
  refine ext_fin4 ?_ ?_ ?_ ?_ <;> simp [henonMapIII, prodXZYW, henon2D]

/-- Inverse $f_{\mathrm{III}}^{-1}$ of the four-dimensional coupled Hénon map. -/
noncomputable def henonMapIIIInv (a₀ a₁ c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (p 2) (p 3)
    (a₀ - p 2 ^ 2 - p 0 + c * (p 2 - p 3))
    (a₁ - p 3 ^ 2 - p 1 - c * (p 2 - p 3))

@[simp]
theorem henonMapIIIInv_apply (a₀ a₁ c x y z w : ℝ) :
    henonMapIIIInv a₀ a₁ c (vec4 x y z w) =
      vec4 z w (a₀ - z ^ 2 - x + c * (z - w)) (a₁ - w ^ 2 - y - c * (z - w)) := by
  simp [henonMapIIIInv]

/-- Coordinate involution $(x, y, z, w) \mapsto (z, w, x, y)$ conjugating $f_{\mathrm{III}}$ to
$f_{\mathrm{III}}^{-1}$. -/
noncomputable def swapXYZW (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  vec4 (p 2) (p 3) (p 0) (p 1)

/-- Time-reversal symmetry $f_{\mathrm{III}}^{-1} = S \circ f_{\mathrm{III}} \circ S$ under
$S(x, y, z, w) = (z, w, x, y)$. -/
theorem henonMapIIIInv_eq_swap_conj (a₀ a₁ c : ℝ) :
    henonMapIIIInv a₀ a₁ c = swapXYZW ∘ henonMapIII a₀ a₁ c ∘ swapXYZW := by
  funext p
  refine ext_fin4 ?_ ?_ ?_ ?_ <;> simp [henonMapIIIInv, henonMapIII, swapXYZW]

/-- Bundled homeomorphism of $\mathbb{R}^4$ induced by $f_{\mathrm{III}}$. -/
noncomputable def henonMapIIIHomeomorph (a₀ a₁ c : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun := henonMapIII a₀ a₁ c
  invFun := henonMapIIIInv a₀ a₁ c
  left_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_
    · simp [henonMapIII, henonMapIIIInv]
    · simp [henonMapIII, henonMapIIIInv]
    · simp only [henonMapIII, henonMapIIIInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIII, henonMapIIIInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
  right_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_
    · simp only [henonMapIII, henonMapIIIInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIII, henonMapIIIInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp [henonMapIII, henonMapIIIInv]
    · simp [henonMapIII, henonMapIIIInv]
  continuous_toFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4
      (((continuous_const.sub (c0.pow 2)).sub c2).add (continuous_const.mul (c0.sub c1)))
      (((continuous_const.sub (c1.pow 2)).sub c3).sub (continuous_const.mul (c0.sub c1)))
      c0 c1
  continuous_invFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4 c2 c3
      (((continuous_const.sub (c2.pow 2)).sub c0).add (continuous_const.mul (c2.sub c3)))
      (((continuous_const.sub (c3.pow 2)).sub c1).sub (continuous_const.mul (c2.sub c3)))

@[simp]
theorem coe_henonMapIIIHomeomorph (a₀ a₁ c : ℝ) :
    (henonMapIIIHomeomorph a₀ a₁ c : _ → _) = henonMapIII a₀ a₁ c := by rfl

@[simp]
theorem coe_henonMapIIIHomeomorph_symm (a₀ a₁ c : ℝ) :
    ((henonMapIIIHomeomorph a₀ a₁ c).symm : _ → _) = henonMapIIIInv a₀ a₁ c := by rfl

/-- Type-B linear change of coordinates $(X, Y, Z, W) = \frac{1}{2}(x + y, x - y, z + w, z - w)$
bundled as a homeomorphism of $\mathbb{R}^4$. -/
noncomputable def typeBCoordHomeomorph :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun p := vec4 ((p 0 + p 1) / 2) ((p 0 - p 1) / 2) ((p 2 + p 3) / 2) ((p 2 - p 3) / 2)
  invFun q := vec4 (q 0 + q 1) (q 0 - q 1) (q 2 + q 3) (q 2 - q 3)
  left_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; ring
  right_inv q := by
    refine ext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; ring
  continuous_toFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4 ((c0.add c1).div_const 2) ((c0.sub c1).div_const 2)
      ((c2.add c3).div_const 2) ((c2.sub c3).div_const 2)
  continuous_invFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4 (c0.add c1) (c0.sub c1) (c2.add c3) (c2.sub c3)

@[simp]
theorem typeBCoordHomeomorph_apply (x y z w : ℝ) :
    typeBCoordHomeomorph (vec4 x y z w) =
      vec4 ((x + y) / 2) ((x - y) / 2) ((z + w) / 2) ((z - w) / 2) := by
  simp [typeBCoordHomeomorph]

@[simp]
theorem typeBCoordHomeomorph_symm_apply (X Y Z W : ℝ) :
    typeBCoordHomeomorph.symm (vec4 X Y Z W) = vec4 (X + Y) (X - Y) (Z + W) (Z - W) := by
  simp [typeBCoordHomeomorph]

/-- Transformed four-dimensional map $F(X, Y, Z, W) = (A_0 - (X^2 + Y^2) - Z,
A_1 - 2 X Y - W + 2 c Y, X, Y)$ in Type-B coordinates. -/
noncomputable def henonMapIIITransformed (A₀ A₁ c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (A₀ - (p 0 ^ 2 + p 1 ^ 2) - p 2)
    (A₁ - 2 * p 0 * p 1 - p 3 + 2 * c * p 1) (p 0) (p 1)

@[simp]
theorem henonMapIIITransformed_apply (A₀ A₁ c X Y Z W : ℝ) :
    henonMapIIITransformed A₀ A₁ c (vec4 X Y Z W) =
      vec4 (A₀ - (X ^ 2 + Y ^ 2) - Z) (A₁ - 2 * X * Y - W + 2 * c * Y) X Y := by
  simp [henonMapIIITransformed]

/-- Inverse $F^{-1}(X, Y, Z, W)$ of the Type-B transformed map $F$. -/
noncomputable def henonMapIIITransformedInv (A₀ A₁ c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (p 2) (p 3)
    (A₀ - (p 2 ^ 2 + p 3 ^ 2) - p 0)
    (A₁ - 2 * p 2 * p 3 - p 1 + 2 * c * p 3)

@[simp]
theorem henonMapIIITransformedInv_apply (A₀ A₁ c X Y Z W : ℝ) :
    henonMapIIITransformedInv A₀ A₁ c (vec4 X Y Z W) =
      vec4 Z W (A₀ - (Z ^ 2 + W ^ 2) - X) (A₁ - 2 * Z * W - Y + 2 * c * W) := by
  simp [henonMapIIITransformedInv]

/-- Exact coordinate conjugacy $T \circ f_{\mathrm{III}}(a_0, a_1, c) =
F((a_0 + a_1)/2, (a_0 - a_1)/2, c) \circ T$. -/
theorem typeBCoord_semiconj_henonMapIII (a₀ a₁ c : ℝ) :
    Function.Semiconj typeBCoordHomeomorph (henonMapIII a₀ a₁ c)
      (henonMapIIITransformed ((a₀ + a₁) / 2) ((a₀ - a₁) / 2) c) := by
  intro p
  rw [← vec4_eta p]
  simp only [henonMapIII_apply, typeBCoordHomeomorph_apply, henonMapIIITransformed_apply]
  refine ext_fin4 ?_ ?_ ?_ ?_
  · simp only [vec4_zero]; ring
  · simp only [vec4_one]; ring
  · simp only [vec4_two]
  · simp only [vec4_three]

/-- Bundled homeomorphism of $\mathbb{R}^4$ induced by the Type-B transformed map $F$. -/
noncomputable def henonMapIIITransformedHomeomorph (A₀ A₁ c : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun := henonMapIIITransformed A₀ A₁ c
  invFun := henonMapIIITransformedInv A₀ A₁ c
  left_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_
    · simp [henonMapIIITransformed, henonMapIIITransformedInv]
    · simp [henonMapIIITransformed, henonMapIIITransformedInv]
    · simp only [henonMapIIITransformed, henonMapIIITransformedInv,
        vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIIITransformed, henonMapIIITransformedInv,
        vec4_zero, vec4_one, vec4_two, vec4_three]; ring
  right_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_
    · simp only [henonMapIIITransformed, henonMapIIITransformedInv,
        vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIIITransformed, henonMapIIITransformedInv,
        vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp [henonMapIIITransformed, henonMapIIITransformedInv]
    · simp [henonMapIIITransformed, henonMapIIITransformedInv]
  continuous_toFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4
      ((continuous_const.sub ((c0.pow 2).add (c1.pow 2))).sub c2)
      (((continuous_const.sub ((continuous_const.mul c0).mul c1)).sub c3).add
        (continuous_const.mul c1))
      c0 c1
  continuous_invFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4 c2 c3
      ((continuous_const.sub ((c2.pow 2).add (c3.pow 2))).sub c0)
      (((continuous_const.sub ((continuous_const.mul c2).mul c3)).sub c1).add
        (continuous_const.mul c3))

@[simp]
theorem coe_henonMapIIITransformedHomeomorph (A₀ A₁ c : ℝ) :
    (henonMapIIITransformedHomeomorph A₀ A₁ c : _ → _) = henonMapIIITransformed A₀ A₁ c := by rfl

@[simp]
theorem coe_henonMapIIITransformedHomeomorph_symm (A₀ A₁ c : ℝ) :
    ((henonMapIIITransformedHomeomorph A₀ A₁ c).symm : _ → _) =
      henonMapIIITransformedInv A₀ A₁ c := by rfl

/-- First factor $f_1(x, y, z, w) = (a_0 - x^2 - w, y, z, x)$ of $f_{\mathrm{IV}}$. -/
noncomputable def henonMapIVStep1 (a₀ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (a₀ - p 0 ^ 2 - p 3) (p 1) (p 2) (p 0)

@[simp]
theorem henonMapIVStep1_apply (a₀ x y z w : ℝ) :
    henonMapIVStep1 a₀ (vec4 x y z w) = vec4 (a₀ - x ^ 2 - w) y z x := by
  simp [henonMapIVStep1]

/-- Second factor $f_2(x, y, z, w) = (x, a_1 - y^2 - w, z, y)$ of $f_{\mathrm{IV}}$. -/
noncomputable def henonMapIVStep2 (a₁ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (p 0) (a₁ - p 1 ^ 2 - p 3) (p 2) (p 1)

@[simp]
theorem henonMapIVStep2_apply (a₁ x y z w : ℝ) :
    henonMapIVStep2 a₁ (vec4 x y z w) = vec4 x (a₁ - y ^ 2 - w) z y := by
  simp [henonMapIVStep2]

/-- Third factor $f_3(x, y, z, w) = (x, y, a_2 - z^2 - w, z)$ of $f_{\mathrm{IV}}$. -/
noncomputable def henonMapIVStep3 (a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (p 0) (p 1) (a₂ - p 2 ^ 2 - p 3) (p 2)

@[simp]
theorem henonMapIVStep3_apply (a₂ x y z w : ℝ) :
    henonMapIVStep3 a₂ (vec4 x y z w) = vec4 x y (a₂ - z ^ 2 - w) z := by
  simp [henonMapIVStep3]

/-- Four-dimensional triply folded Hénon-type map $f_{\mathrm{IV}}(x, y, z, w) =
(a_0 - x^2 - w, a_1 - y^2 - x, a_2 - z^2 - y, z)$. -/
noncomputable def henonMapIV (a₀ a₁ a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (a₀ - p 0 ^ 2 - p 3) (a₁ - p 1 ^ 2 - p 0) (a₂ - p 2 ^ 2 - p 1) (p 2)

@[simp]
theorem henonMapIV_apply (a₀ a₁ a₂ x y z w : ℝ) :
    henonMapIV a₀ a₁ a₂ (vec4 x y z w) =
      vec4 (a₀ - x ^ 2 - w) (a₁ - y ^ 2 - x) (a₂ - z ^ 2 - y) z := by
  simp [henonMapIV]

/-- Compound factorization $f_{\mathrm{IV}} = f_3 \circ f_2 \circ f_1$. -/
theorem henonMapIV_eq_comp (a₀ a₁ a₂ : ℝ) :
    henonMapIV a₀ a₁ a₂ = henonMapIVStep3 a₂ ∘ henonMapIVStep2 a₁ ∘ henonMapIVStep1 a₀ := by
  funext p
  refine ext_fin4 ?_ ?_ ?_ ?_ <;>
    simp [henonMapIV, henonMapIVStep1, henonMapIVStep2, henonMapIVStep3]

/-- Explicit polynomial inverse $f_{\mathrm{IV}}^{-1}$ of the 4D triply folded Hénon map. -/
noncomputable def henonMapIVInv (a₀ a₁ a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let y₀ := a₂ - p 2 - p 3 ^ 2
  let x₀ := a₁ - p 1 - y₀ ^ 2
  vec4 x₀ y₀ (p 3) (a₀ - p 0 - x₀ ^ 2)

@[simp]
theorem henonMapIVInv_apply (a₀ a₁ a₂ x y z w : ℝ) :
    henonMapIVInv a₀ a₁ a₂ (vec4 x y z w) =
      vec4 (a₁ - y - (a₂ - z - w ^ 2) ^ 2) (a₂ - z - w ^ 2) w
        (a₀ - x - (a₁ - y - (a₂ - z - w ^ 2) ^ 2) ^ 2) := by
  simp [henonMapIVInv]

/-- Bundled homeomorphism of $\mathbb{R}^4$ induced by $f_{\mathrm{IV}}$. -/
noncomputable def henonMapIVHomeomorph (a₀ a₁ a₂ : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun := henonMapIV a₀ a₁ a₂
  invFun := henonMapIVInv a₀ a₁ a₂
  left_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_
    · simp only [henonMapIV, henonMapIVInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIV, henonMapIVInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp [henonMapIV, henonMapIVInv]
    · simp only [henonMapIV, henonMapIVInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
  right_inv p := by
    refine ext_fin4 ?_ ?_ ?_ ?_
    · simp only [henonMapIV, henonMapIVInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIV, henonMapIVInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp only [henonMapIV, henonMapIVInv, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
    · simp [henonMapIV, henonMapIVInv]
  continuous_toFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    exact continuous_vec4 ((continuous_const.sub (c0.pow 2)).sub c3)
      ((continuous_const.sub (c1.pow 2)).sub c0)
      ((continuous_const.sub (c2.pow 2)).sub c1) c2
  continuous_invFun := by
    have c0 := continuous_coord (d := 4) 0
    have c1 := continuous_coord (d := 4) 1
    have c2 := continuous_coord (d := 4) 2
    have c3 := continuous_coord (d := 4) 3
    have hy₀ : Continuous (fun p : EuclideanSpace ℝ (Fin 4) ↦ a₂ - p 2 - p 3 ^ 2) :=
      (continuous_const.sub c2).sub (c3.pow 2)
    have hx₀ : Continuous (fun p : EuclideanSpace ℝ (Fin 4) ↦
        a₁ - p 1 - (a₂ - p 2 - p 3 ^ 2) ^ 2) :=
      (continuous_const.sub c1).sub (hy₀.pow 2)
    exact continuous_vec4 hx₀ hy₀ c3 ((continuous_const.sub c0).sub (hx₀.pow 2))

@[simp]
theorem coe_henonMapIVHomeomorph (a₀ a₁ a₂ : ℝ) :
    (henonMapIVHomeomorph a₀ a₁ a₂ : _ → _) = henonMapIV a₀ a₁ a₂ := by rfl

@[simp]
theorem coe_henonMapIVHomeomorph_symm (a₀ a₁ a₂ : ℝ) :
    ((henonMapIVHomeomorph a₀ a₁ a₂).symm : _ → _) = henonMapIVInv a₀ a₁ a₂ := by rfl

end Papers.arxiv_2509_08251
