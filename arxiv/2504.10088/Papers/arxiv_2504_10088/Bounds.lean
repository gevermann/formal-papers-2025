module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyanendra K. Verma, Nupur Patanker, Abhay
   Kumar Singh, "Code size constraints in b-symbol read channels: A bound analysis",
   arXiv:2504.10088, https://arxiv.org/abs/2504.10088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbolBounds
public import Papers.arxiv_2504_10088.Preliminaries

/-!
# Code-Size Bounds for $b$-Symbol Read Channels (`arXiv:2504.10088`, §4)

Formalization of Section 4 (`\label{additivebound}`, lines 542–673) of Verma, Patanker, and Singh,
*Code Size Constraints in $b$-symbol Read Channels: A Bound Analysis* (`arXiv:2504.10088`), built on
`Papers.«arxiv-2504.10088».Preliminaries` and `PaperLib.InformationTheory.Coding.BSymbolBounds`:

1. **Even-distance $b$-symbol Johnson bound (`\label{jboundeven}`)**: division-free bound
   `thm_jboundeven_mul`, denominator-guarded exact quotient form `thm_jboundeven`, unguarded
   Lean-totalized real form `thm_jboundeven_real`, and concrete witness `thm_jboundeven_witness`
   separating positive sphere volume at `(b, q, n, d, t) = (2, 2, 4, 4, 1)` from zero sphere volume
   `S_2(4, 1) = 0` at `(2, 2, 4, 2, 0)`.
2. **Field-extension isometric embedding (`\label{btoham}`)**: `prop_btoham`, constructing a
   degree-`b` finite-field extension `E / F` with primitive element `γ` and minimal polynomial `f`
   of degree `b` such that `bSymbolExtensionEmbed b n γ` preserves cardinality, minimum distance,
   and word weights for every nonempty code `C : Finset (Fin n → F)`.
3. **Restricted Johnson bound (`\label{rjbound}`)**: `cor_rjbound_real` and `cor_rjbound`.
4. **Plotkin bound (`\label{plotb}`) and attainment example**: `erratum_plotb_r_not_posInt`
   (refuting the source statement that `r = 1 - q^{-b}` is a positive integer), repaired
   `cor_plotb_real` / `cor_plotb`, and `example_plotkin_attainment` attaining
   `A_3(7, 7, 2) = 8` via the explicit `8`-word binary code of length `7`.
5. **Sphere-packing bound (`\label{spb}`)**: `cor_spb`.
6. **Gilbert–Varshamov erratum (`\label{Gilbert}`) and example (`\label{gvexamlple}`)**:
   `erratum_gilbert_counterexample` refuting the false source lower bound at `(b, q, n, d) =
   (2, 2, 4, 2)` (`256 / 13 > 16`), sharp repaired `cor_gilbert_repaired` and conditional bridge
   `cor_gilbert_bridge`, plus `example_gv` verifying `8.368... ∈ (8, 9)` and constructing an
   explicit `[10, 5, d_3 = 8]_2` linear code showing `32 ≤ A_3(10, 8, 2)` (hence `A_3(10, 8, 2) ≠
   23`).
7. **Elias bound (`\label{elias}`)**: `cor_elias`.

## Main declarations

* `Papers.arxiv_2504_10088.thm_jboundeven_mul`,
  `Papers.arxiv_2504_10088.thm_jboundeven_denoms_pos`,
  `Papers.arxiv_2504_10088.thm_jboundeven`,
  `Papers.arxiv_2504_10088.thm_jboundeven_real`,
  `Papers.arxiv_2504_10088.thm_jboundeven_witness`.
* `Papers.arxiv_2504_10088.prop_btoham`.
* `Papers.arxiv_2504_10088.cor_rjbound_real`,
  `Papers.arxiv_2504_10088.cor_rjbound`.
* `Papers.arxiv_2504_10088.erratum_plotb_r_not_posInt`,
  `Papers.arxiv_2504_10088.cor_plotb_real`,
  `Papers.arxiv_2504_10088.cor_plotb`,
  `Papers.arxiv_2504_10088.example_plotkin_attainment`.
* `Papers.arxiv_2504_10088.cor_spb`.
* `Papers.arxiv_2504_10088.erratum_gilbert_counterexample`,
  `Papers.arxiv_2504_10088.cor_gilbert_repaired`,
  `Papers.arxiv_2504_10088.cor_gilbert_bridge`,
  `Papers.arxiv_2504_10088.example_gv`.
* `Papers.arxiv_2504_10088.cor_elias`.

## Source correspondence

`Nupur_trial.tex` (Section 4, `\label{additivebound}`,
lines 542–673):
* Lines 545–579 (Theorem `\label{jboundeven}`): `thm_jboundeven_mul`,
  `thm_jboundeven_denoms_pos`, `thm_jboundeven`, `thm_jboundeven_real`, `thm_jboundeven_witness`.
* Lines 591–595 (Proposition `\label{btoham}`): `prop_btoham`.
* Lines 604–612 (Corollary `\label{rjbound}`): `cor_rjbound_real`, `cor_rjbound`.
* Lines 615–626 (Corollary `\label{plotb}`): `erratum_plotb_r_not_posInt`, `cor_plotb_real`,
  `cor_plotb`.
* Lines 627–636 (Plotkin attainment example): `example_plotkin_attainment`.
* Lines 645–649 (Corollary `\label{spb}`): `cor_spb`.
* Lines 654–658 (Corollary `\label{Gilbert}`): `erratum_gilbert_counterexample`,
  `cor_gilbert_repaired`, `cor_gilbert_bridge`.
* Lines 660–666 (Example `\label{gvexamlple}`): `example_gv`.
* Lines 667–673 (Corollary `\label{elias}`): `cor_elias`.

-/

@[expose] public section

namespace Papers.arxiv_2504_10088

open TauCeti

private lemma cast_hammingBallVolume_pow {q : ℕ} (hq : 1 ≤ q) (b n m : ℕ) :
    (hammingBallVolume (q ^ b) n m : ℝ) =
      ∑ i ∈ Finset.range (m + 1), (n.choose i : ℝ) * ((q : ℝ) ^ b - 1) ^ i := by
  have hqb : 1 ≤ q ^ b := Nat.one_le_pow b q hq
  rw [hammingBallVolume_def]
  push_cast [hqb]
  rfl

/-! ### 1. Even-distance $b$-symbol Johnson bound (`\label{jboundeven}`) -/

section EvenJohnsonBound

/-- **Division-free even-distance $b$-symbol Johnson bound** over a finite field `F`: for `d = 2 * t
+ 2` and any `b, n : ℕ`,
`A_b(n, d, q) * (B_b(n, t) * A_b(n, d, t + 1, q) + S_b(n, t + 1)) ≤ q^n * A_b(n, d, t + 1, q)`,
where `q = Fintype.card F`. -/
theorem thm_jboundeven_mul (F : Type*) [Field F] [Fintype F] {b n d t : ℕ}
    (hd : d = 2 * t + 2) :
    let q := Fintype.card F
    maxBSymbolCodeCard b q n d *
        (bSymbolBallVolume b q n t * maxBSymbolConstWeightCodeCard b q n d (t + 1) +
          bSymbolSphereVolume b q n (t + 1)) ≤
      q ^ n * maxBSymbolConstWeightCodeCard b q n d (t + 1) := by
  have hq : 2 ≤ Fintype.card F := two_le_card_field F
  subst hd
  rcases Nat.eq_zero_or_pos (Fintype.card F) with h0 | _
  · omega
  · exact maxBSymbolCodeCard_even_johnson_mul_le b (Fintype.card F) n t

/-- **Nonvanishing denominators for the even-distance Johnson bound**: over any finite field `F`,
if `0 < bSymbolSphereVolume b (Fintype.card F) n (t + 1)`, then both the inner denominator
`maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1)` and the outer denominator
`bSymbolBallVolume b (Fintype.card F) n t + S_b(n, t + 1) / A_b(n, d, t + 1, q)` are strictly
positive. -/
theorem thm_jboundeven_denoms_pos (F : Type*) [Field F] [Fintype F] {b n d t : ℕ}
    (hsph : 0 < bSymbolSphereVolume b (Fintype.card F) n (t + 1)) :
    let q := Fintype.card F
    0 < maxBSymbolConstWeightCodeCard b q n d (t + 1) ∧
      (0 : ℝ) < (bSymbolBallVolume b q n t : ℝ) +
        (bSymbolSphereVolume b q n (t + 1) : ℝ) /
          (maxBSymbolConstWeightCodeCard b q n d (t + 1) : ℝ) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hA : 0 < maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) :=
    maxBSymbolConstWeightCodeCard_pos b hq n d (t + 1) hsph
  have hvol : 0 < bSymbolBallVolume b (Fintype.card F) n t :=
    bSymbolBallVolume_pos b hq n t
  refine ⟨hA, ?_⟩
  positivity

/-- **Even-distance $b$-symbol Johnson bound** (guarded quotient form) over a finite field `F`:
for `d = 2 * t + 2` and `0 < bSymbolSphereVolume b (Fintype.card F) n (t + 1)` (ensuring neither
inner nor outer denominator vanishes),
`A_b(n, d, q) ≤ q^n / (B_b(n, t) + S_b(n, t + 1) / A_b(n, d, t + 1, q))`. -/
theorem thm_jboundeven (F : Type*) [Field F] [Fintype F] {b n d t : ℕ}
    (hd : d = 2 * t + 2)
    (hsph : 0 < bSymbolSphereVolume b (Fintype.card F) n (t + 1)) :
    let q := Fintype.card F
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      (q : ℝ) ^ n / ((bSymbolBallVolume b q n t : ℝ) +
        (bSymbolSphereVolume b q n (t + 1) : ℝ) /
          (maxBSymbolConstWeightCodeCard b q n d (t + 1) : ℝ)) := by
  obtain ⟨hA_nat, hden⟩ := thm_jboundeven_denoms_pos F (d := d) hsph
  have hA : (0 : ℝ) < maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) := by
    exact_mod_cast hA_nat
  have hmul : (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) *
      ((bSymbolBallVolume b (Fintype.card F) n t : ℝ) *
        (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) : ℝ) +
        (bSymbolSphereVolume b (Fintype.card F) n (t + 1) : ℝ)) ≤
      (Fintype.card F : ℝ) ^ n *
        (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) : ℝ) := by
    exact_mod_cast thm_jboundeven_mul F (b := b) (n := n) hd
  dsimp only
  rw [le_div_iff₀ hden]
  refine le_of_mul_le_mul_right ?_ hA
  calc
    (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) *
        ((bSymbolBallVolume b (Fintype.card F) n t : ℝ) +
          (bSymbolSphereVolume b (Fintype.card F) n (t + 1) : ℝ) /
            (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) : ℝ)) *
        (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) : ℝ)
      = (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) *
          ((bSymbolBallVolume b (Fintype.card F) n t : ℝ) *
            (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) : ℝ) +
            (bSymbolSphereVolume b (Fintype.card F) n (t + 1) : ℝ)) := by field_simp
    _ ≤ (Fintype.card F : ℝ) ^ n *
          (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d (t + 1) : ℝ) := hmul

/-- **Even-distance $b$-symbol Johnson bound** (unguarded Lean-totalized real form) over a finite
field `F`: for `d = 2 * t + 2` and any `b, n : ℕ`,
`A_b(n, d, q) ≤ q^n / (B_b(n, t) + S_b(n, t + 1) / A_b(n, d, t + 1, q))` in `ℝ` (where `0 / 0 = 0`
if the sphere of radius `t + 1` is empty). -/
theorem thm_jboundeven_real (F : Type*) [Field F] [Fintype F] {b n d t : ℕ}
    (hd : d = 2 * t + 2) :
    let q := Fintype.card F
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      (q : ℝ) ^ n / ((bSymbolBallVolume b q n t : ℝ) +
        (bSymbolSphereVolume b q n (t + 1) : ℝ) /
          (maxBSymbolConstWeightCodeCard b q n d (t + 1) : ℝ)) := by
  subst hd
  exact maxBSymbolCodeCard_even_johnson_le Fintype.card_pos

/-- **Concrete `[Nontrivial]` witness for the even-distance Johnson bound** over `ZMod 2`:
at `(b, n, d, t) = (2, 4, 4, 1)` the radius-`2` sphere volume is positive
(`bSymbolSphereVolume 2 2 4 2 = 4`), neither denominator vanishes, and `thm_jboundeven` yields
`4 ≤ 16 / 3`; whereas at `(b, n, d, t) = (2, 4, 2, 0)` the radius-`1` sphere is empty
(`S_2(4, 1) = 0`) and `A_2(4, 2, 1, 2) = 0`. -/
theorem thm_jboundeven_witness :
    let q := Fintype.card (ZMod 2)
    0 < bSymbolSphereVolume 2 q 4 2 ∧
      0 < maxBSymbolConstWeightCodeCard 2 q 4 4 2 ∧
      (0 : ℝ) < (bSymbolBallVolume 2 q 4 1 : ℝ) +
        (bSymbolSphereVolume 2 q 4 2 : ℝ) /
          (maxBSymbolConstWeightCodeCard 2 q 4 4 2 : ℝ) ∧
      (maxBSymbolCodeCard 2 q 4 4 : ℝ) ≤
        (q : ℝ) ^ 4 / ((bSymbolBallVolume 2 q 4 1 : ℝ) +
          (bSymbolSphereVolume 2 q 4 2 : ℝ) /
            (maxBSymbolConstWeightCodeCard 2 q 4 4 2 : ℝ)) ∧
      bSymbolSphereVolume 2 q 4 1 = 0 ∧
      maxBSymbolConstWeightCodeCard 2 q 4 2 1 = 0 := by
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hsph2 : 0 < bSymbolSphereVolume 2 2 4 2 := by
    rw [bSymbolSphereVolume_eq_card]
    decide
  have hsph1 : bSymbolSphereVolume 2 2 4 1 = 0 := by
    rw [bSymbolSphereVolume_eq_card]
    decide
  have hA1 : maxBSymbolConstWeightCodeCard 2 2 4 2 1 = 0 := by
    classical
    rw [maxBSymbolConstWeightCodeCard_def]
    refine Finset.sup_eq_zero.mpr fun C hC ↦ ?_
    obtain ⟨⟨c, hc⟩, hwt, -⟩ := (Finset.mem_filter.mp hC).2
    have hmem : c ∈ bSymbolSphere 2 (0 : Fin 4 → Fin 2) 1 := by
      rw [mem_bSymbolSphere, bSymbolDist_zero_left]
      exact hwt c hc
    have hpos : 0 < bSymbolSphereVolume 2 2 4 1 := by
      rw [bSymbolSphereVolume_eq_card, Finset.card_pos]
      exact ⟨c, hmem⟩
    omega
  obtain ⟨hA2, hden⟩ := thm_jboundeven_denoms_pos (ZMod 2) (b := 2) (n := 4) (d := 4) (t := 1)
    (by simpa [hq] using hsph2)
  have hjb := thm_jboundeven (ZMod 2) (b := 2) (n := 4) (d := 4) (t := 1)
    rfl (by simpa [hq] using hsph2)
  exact ⟨by simpa [hq] using hsph2, hA2, hden, hjb, by simpa [hq] using hsph1,
    by simpa [hq] using hA1⟩

end EvenJohnsonBound

/-! ### 2. Field-extension isometric embedding (`\label{btoham}`) -/

section FieldExtensionEmbedding

/-- **Field-extension isometric embedding** (`\label{btoham}`): over any finite field `F` with
`1 ≤ b`, there exists a degree-`b` extension field `E / F` with primitive element `γ : E` and
monic irreducible polynomial `f : Polynomial F` of degree `b` (`Polynomial.aeval γ f = 0`,
`Algebra.adjoin F {γ} = ⊤`, `Fintype.card E = (Fintype.card F) ^ b`, `Module.finrank F E = b`)
such that for every nonempty code `C : Finset (Fin n → F)` with `bSymbolMinDist b (C : Set _) = d`,
its image `C' := C.image (bSymbolExtensionEmbed b n γ)` over `E` satisfies `C'.card = C.card`,
`Set.hammingMinDist (C' : Set _) = d`, and `hammingNorm (bSymbolExtensionEmbed b n γ c) =
bSymbolWeight b c` for every `c ∈ C`. -/
theorem prop_btoham {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (hb : 1 ≤ b) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Fintype E) (_ : DecidableEq E)
      (γ : E) (f : Polynomial F),
      f.Monic ∧ Irreducible f ∧ f.natDegree = b ∧ Polynomial.aeval γ f = 0 ∧
        Algebra.adjoin F ({γ} : Set E) = ⊤ ∧ Fintype.card E = Fintype.card F ^ b ∧
        Module.finrank F E = b ∧
        ∀ {n d : ℕ} (C : Finset (Fin n → F)), C.Nonempty →
          bSymbolMinDist b (C : Set (Fin n → F)) = d →
          let C' : Finset (Fin n → E) := C.image (bSymbolExtensionEmbed b n γ)
          C'.card = C.card ∧
            Set.hammingMinDist (C' : Set (Fin n → E)) = d ∧
            ∀ c ∈ C, hammingNorm (bSymbolExtensionEmbed b n γ c) = bSymbolWeight b c := by
  classical
  obtain ⟨E, hF, hAlg, hFin, γ, f, hmon, hirr, hdeg, haeval, hadj, hcardE, hfin, hli⟩ :=
    exists_bSymbolFieldExtension F hb
  refine ⟨E, hF, hAlg, hFin, inferInstance, γ, f, hmon, hirr, hdeg, haeval, hadj, hcardE, hfin,
    ?_⟩
  intro n d C _ hmin
  have hinj := bSymbolExtensionEmbed_injective (F := F) hb n hli
  let C' : Finset (Fin n → E) := C.image (bSymbolExtensionEmbed b n γ)
  refine ⟨Finset.card_image_of_injective C hinj, ?_,
    fun c _ ↦ hammingNorm_bSymbolExtensionEmbed hli c⟩
  rw [← hmin, Set.hammingMinDist_def, bSymbolMinDist_def]
  congr 1
  ext m
  constructor
  · rintro ⟨_, hx', _, hy', hxy', rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx') with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy') with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hxy' (congrArg _ h),
      (hammingDist_bSymbolExtensionEmbed hli x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy,
      hinj.ne hxy, hammingDist_bSymbolExtensionEmbed hli x y⟩

end FieldExtensionEmbedding

/-! ### 3. Restricted Johnson bound (`\label{rjbound}`) -/

section RestrictedJohnsonBound

/-- **Restricted Johnson bound for $b$-symbol distance** (real form) over a finite field `F`: for
`1 ≤ b` and `0 < n`, whenever the denominator
`d - 2 * w + q^b * w^2 / ((q^b - 1) * n)` is positive (`q = Fintype.card F`),
`A_b(n, d, w, q) ≤ d / (d - 2 * w + q^b * w^2 / ((q^b - 1) * n))`. -/
theorem cor_rjbound_real (F : Type*) [Field F] [Fintype F] {b n d w : ℕ}
    (hb : 1 ≤ b) (hn : 0 < n)
    (hden : 0 < (d : ℝ) - 2 * w + (Fintype.card F : ℝ) ^ b * w ^ 2 /
      (((Fintype.card F : ℝ) ^ b - 1) * n)) :
    (maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w : ℝ) ≤
      (d : ℝ) / ((d : ℝ) - 2 * w + (Fintype.card F : ℝ) ^ b * w ^ 2 /
        (((Fintype.card F : ℝ) ^ b - 1) * n)) :=
  maxBSymbolConstWeightCodeCard_cast_le_restrictedJohnson hb hn Fintype.one_lt_card hden

/-- **Restricted Johnson bound for $b$-symbol distance** (floor form) over a finite field `F`: for
`1 ≤ b` and `0 < n`, whenever the denominator
`d - 2 * w + q^b * w^2 / ((q^b - 1) * n)` is positive (`q = Fintype.card F`),
`A_b(n, d, w, q) ≤ ⌊d / (d - 2 * w + q^b * w^2 / ((q^b - 1) * n))⌋`. -/
theorem cor_rjbound (F : Type*) [Field F] [Fintype F] {b n d w : ℕ}
    (hb : 1 ≤ b) (hn : 0 < n)
    (hden : 0 < (d : ℝ) - 2 * w + (Fintype.card F : ℝ) ^ b * w ^ 2 /
      (((Fintype.card F : ℝ) ^ b - 1) * n)) :
    maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w ≤
      Nat.floor ((d : ℝ) / ((d : ℝ) - 2 * w + (Fintype.card F : ℝ) ^ b * w ^ 2 /
        (((Fintype.card F : ℝ) ^ b - 1) * n))) :=
  maxBSymbolConstWeightCodeCard_le_restrictedJohnson hb hn Fintype.one_lt_card hden

end RestrictedJohnsonBound

/-! ### 4. Plotkin bound (`\label{plotb}`) and attainment example -/

section PlotkinBound

/-- **Erratum 5 disproof for the Plotkin bound statement**: over any finite field `F` with `1 ≤ b`,
the quantity `r = 1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))` satisfies `0 < r ∧ r < 1`, so `r` can
never be a positive integer (`∀ m : ℕ, 0 < m → (m : ℝ) ≠ r`). This documents the source typo
"$r, n$ be positive integers" for "$d, n$ be positive integers". -/
theorem erratum_plotb_r_not_posInt (F : Type*) [Field F] [Fintype F] {b : ℕ} (hb : 1 ≤ b) :
    let r : ℝ := 1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))
    (0 < r ∧ r < 1) ∧ ∀ m : ℕ, 0 < m → (m : ℝ) ≠ r := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast two_le_card_field F
  have hpow_ge : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ b := by
    calc
      (2 : ℝ) ≤ (Fintype.card F : ℝ) := hq
      _ = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card F : ℝ) ^ b := pow_le_pow_right₀ (by linarith) hb
  have hinv_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (-(b : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    positivity
  have hinv_lt : (Fintype.card F : ℝ) ^ (-(b : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, fun m hm heq ↦ ?_⟩
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- **Plotkin bound for $b$-symbol distance** (real form) over a finite field `F`: for `1 ≤ b`
and `(1 - q^{-b}) * n < d` (`q = Fintype.card F`),
`A_b(n, d, q) ≤ d / (d - (1 - q^{-b}) * n)`. -/
theorem cor_plotb_real (F : Type*) [Field F] [Fintype F] {b n d : ℕ}
    (hb : 1 ≤ b)
    (hrn : (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n < d) :
    (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) ≤
      (d : ℝ) / ((d : ℝ) - (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n) :=
  maxBSymbolCodeCard_plotkin_le hb (two_le_card_field F) hrn

/-- **Repaired Plotkin bound for $b$-symbol distance** (floor form) over a finite field `F`: for
`1 ≤ b` and `(1 - q^{-b}) * n < d` (`q = Fintype.card F`),
`A_b(n, d, q) ≤ ⌊d / (d - (1 - q^{-b}) * n)⌋`. -/
theorem cor_plotb (F : Type*) [Field F] [Fintype F] {b n d : ℕ}
    (hb : 1 ≤ b)
    (hrn : (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n < d) :
    maxBSymbolCodeCard b (Fintype.card F) n d ≤
      Nat.floor ((d : ℝ) / ((d : ℝ) - (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n)) :=
  maxBSymbolCodeCard_plotkin_floor_le hb (two_le_card_field F) hrn

/-- **Plotkin bound attainment example** (`n = 7, b = 3, d = 7, q = 2`): the explicit `8`-word
binary code `C : Finset (Fin 7 → ZMod 2)` has `C.card = 8`, `bSymbolMinDist 3 (C : Set _) = 7`,
Plotkin upper bound `⌊7 / (7 - (1 - 2^{-3}) * 7)⌋ = 8`, and `maxBSymbolCodeCard 3 2 7 7 = 8`. -/
theorem example_plotkin_attainment :
    let w₀ : Fin 7 → ZMod 2 := ![1, 1, 1, 1, 1, 1, 1]
    let w₁ : Fin 7 → ZMod 2 := ![0, 1, 0, 0, 0, 1, 1]
    let w₂ : Fin 7 → ZMod 2 := ![1, 0, 1, 0, 0, 0, 1]
    let w₃ : Fin 7 → ZMod 2 := ![1, 1, 0, 1, 0, 0, 0]
    let w₄ : Fin 7 → ZMod 2 := ![0, 1, 1, 0, 1, 0, 0]
    let w₅ : Fin 7 → ZMod 2 := ![0, 0, 1, 1, 0, 1, 0]
    let w₆ : Fin 7 → ZMod 2 := ![1, 0, 0, 0, 1, 1, 0]
    let w₇ : Fin 7 → ZMod 2 := ![0, 0, 0, 1, 1, 0, 1]
    let C : Finset (Fin 7 → ZMod 2) := {w₀, w₁, w₂, w₃, w₄, w₅, w₆, w₇}
    C.card = 8 ∧
      bSymbolMinDist 3 (C : Set (Fin 7 → ZMod 2)) = 7 ∧
      Nat.floor ((7 : ℝ) / (7 - (1 - (2 : ℝ) ^ (-(3 : ℤ))) * 7)) = 8 ∧
      maxBSymbolCodeCard 3 2 7 7 = 8 := by
  intro w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ C
  let w : Fin 8 → Fin 7 → ZMod 2 := ![w₀, w₁, w₂, w₃, w₄, w₅, w₆, w₇]
  have hinj : Function.Injective w := by decide
  have hsep : ∀ i j : Fin 8, i ≠ j → 7 ≤ bSymbolDist 3 (w i) (w j) := by decide
  have hC_eq : C = Finset.univ.image w := by
    ext x
    simp only [C, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, w]
    tauto
  have hcard : C.card = 8 := by
    rw [hC_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 7 ≤ bSymbolDist 3 x y := by
    intro x hx y hy hxy
    rw [hC_eq] at hx hy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    exact hsep i j fun h ↦ hxy (congrArg w h)
  have hnt : (C : Set (Fin 7 → ZMod 2)).Nontrivial := by
    refine ⟨w₀, Finset.mem_coe.mpr (by simp [C]), w₁, Finset.mem_coe.mpr (by simp [C]), ?_⟩
    exact hinj.ne (by decide : (0 : Fin 8) ≠ 1)
  have hmin : bSymbolMinDist 3 (C : Set (Fin 7 → ZMod 2)) = 7 := by
    refine le_antisymm (bSymbolMinDist_le_card 3 (C : Set (Fin 7 → ZMod 2))) ?_
    exact (le_bSymbolMinDist_iff hnt).mpr hdist
  have hfloor : Nat.floor ((7 : ℝ) / (7 - (1 - (2 : ℝ) ^ (-(3 : ℤ))) * 7)) = 8 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hup : maxBSymbolCodeCard 3 2 7 7 ≤ 8 := by
    have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hplot := cor_plotb (ZMod 2) (b := 3) (n := 7) (d := 7)
      (by decide) (by rw [hq]; norm_num)
    rw [hq] at hplot
    exact hplot.trans_eq hfloor
  have hlo : 8 ≤ maxBSymbolCodeCard 3 2 7 7 := by
    have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hle := card_le_maxBSymbolCodeCard_over_field (b := 3) (n := 7) (d := 7) hdist
    rw [hcard, hq] at hle
    exact hle
  exact ⟨hcard, hmin, hfloor, le_antisymm hup hlo⟩

end PlotkinBound

/-! ### 5. Sphere-packing bound (`\label{spb}`) -/

section SpherePackingBound

/-- **Sphere-packing type bound for $b$-symbol distance** (`\label{spb}`) over a finite field `F`:
for `1 ≤ b`, `1 ≤ d`, and `t = (d - 1) / 2`,
`A_b(n, d, q) ≤ q^{b * n} / ∑ i ∈ range (t + 1), C(n, i) * (q^b - 1)^i`,
where `q = Fintype.card F`. -/
theorem cor_spb (F : Type*) [Field F] [Fintype F] {b n d : ℕ}
    (hb : 1 ≤ b) (hd1 : 1 ≤ d) :
    let q := Fintype.card F
    let t := (d - 1) / 2
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      (q : ℝ) ^ (b * n) /
        ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ) * ((q : ℝ) ^ b - 1) ^ i := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  dsimp only
  rw [← cast_hammingBallVolume_pow hq b n ((d - 1) / 2)]
  exact maxBSymbolCodeCard_spherePacking_le hb hq hd1

end SpherePackingBound

/-! ### 6. Gilbert–Varshamov erratum (`\label{Gilbert}`) and example (`\label{gvexamlple}`) -/

section GilbertBoundAndErratum

/-- **Erratum 1 disproof for the claimed Gilbert–Varshamov lower bound** (`\label{Gilbert}`):
at `(b, q, n, d) = (2, 2, 4, 2)` (`1 ≤ b ≤ n`, `2 ≤ d ≤ n`, `q = Fintype.card (ZMod 2)`), every
binary code of length `4` has size at most `16`, whereas the claimed lower bound evaluates to
`256 / 13 > 16`, refuting the universally quantified claim. -/
theorem erratum_gilbert_counterexample :
    (maxBSymbolCodeCard 2 2 4 2 : ℝ) ≤ 16 ∧
      16 < (2 : ℝ) ^ (2 * 4) /
        ∑ i ∈ Finset.range 2, (Nat.choose 4 i : ℝ) * ((2 : ℝ) ^ 2 - 1) ^ i ∧
      ¬ (∀ (b n d : ℕ), 1 ≤ b → b ≤ n → 1 ≤ d → d ≤ n →
        (2 : ℝ) ^ (b * n) /
          ∑ i ∈ Finset.range d, (n.choose i : ℝ) * ((2 : ℝ) ^ b - 1) ^ i ≤
            (maxBSymbolCodeCard b 2 n d : ℝ)) := by
  have hle16 : maxBSymbolCodeCard 2 2 4 2 ≤ 16 := by
    obtain ⟨C, -, -, hcard⟩ :=
      exists_bSymbolCode_card_eq_maxBSymbolCodeCard 2 (by decide : 1 ≤ 2) 4 2
    have huniv := Finset.card_le_univ C
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at huniv
    omega
  have hcast : (maxBSymbolCodeCard 2 2 4 2 : ℝ) ≤ 16 := by exact_mod_cast hle16
  have hgt16 : 16 < (2 : ℝ) ^ (2 * 4) /
      ∑ i ∈ Finset.range 2, (Nat.choose 4 i : ℝ) * ((2 : ℝ) ^ 2 - 1) ^ i := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  refine ⟨hcast, hgt16, fun h ↦ ?_⟩
  have hinst := h 2 4 2 (by decide) (by decide) (by decide) (by decide)
  linarith

/-- **Sharp repaired Gilbert–Varshamov bound** over a finite field `F`: for `1 ≤ d` and any
`b, n : ℕ`, `q^n / B_b(n, d - 1) ≤ A_b(n, d, q)` where `q = Fintype.card F`. -/
theorem cor_gilbert_repaired (F : Type*) [Field F] [Fintype F] {b n d : ℕ}
    (hd1 : 1 ≤ d) :
    let q := Fintype.card F
    (q : ℝ) ^ n / (bSymbolBallVolume b q n (d - 1) : ℝ) ≤
      (maxBSymbolCodeCard b q n d : ℝ) :=
  div_bSymbolBallVolume_le_maxBSymbolCodeCard b Fintype.card_pos n hd1

/-- **Conditional bridge to the extension-ball lower bound**: over a finite field `F` (`q =
Fintype.card F`) with `1 ≤ b` and `1 ≤ d`, whenever
`q^{(b - 1) * n} * B_b(n, d - 1) ≤ ∑ i ∈ range d, C(n, i) * (q^b - 1)^i`, the lower bound
`q^{b * n} / ∑ i ∈ range d, C(n, i) * (q^b - 1)^i ≤ A_b(n, d, q)` holds. -/
theorem cor_gilbert_bridge (F : Type*) [Field F] [Fintype F] {b n d : ℕ}
    (hb : 1 ≤ b) (hd1 : 1 ≤ d)
    (hvol : Fintype.card F ^ ((b - 1) * n) *
        bSymbolBallVolume b (Fintype.card F) n (d - 1) ≤
      ∑ i ∈ Finset.range d, n.choose i * (Fintype.card F ^ b - 1) ^ i) :
    let q := Fintype.card F
    (q : ℝ) ^ (b * n) /
        ∑ i ∈ Finset.range d, (n.choose i : ℝ) * ((q : ℝ) ^ b - 1) ^ i ≤
      (maxBSymbolCodeCard b q n d : ℝ) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hqb : 1 ≤ Fintype.card F ^ b := Nat.one_le_pow b (Fintype.card F) hq
  have hV_pos : (0 : ℝ) < (bSymbolBallVolume b (Fintype.card F) n (d - 1) : ℝ) := by
    exact_mod_cast bSymbolBallVolume_pos b hq n (d - 1)
  have hsum_eq : (∑ i ∈ Finset.range d, (n.choose i : ℝ) *
        ((Fintype.card F : ℝ) ^ b - 1) ^ i) =
      ((∑ i ∈ Finset.range d, n.choose i * (Fintype.card F ^ b - 1) ^ i : ℕ) : ℝ) := by
    push_cast [hqb]
    rfl
  have hsum_pos : (0 : ℝ) < ∑ i ∈ Finset.range d, (n.choose i : ℝ) *
      ((Fintype.card F : ℝ) ^ b - 1) ^ i := by
    rw [hsum_eq]
    have hpow_pos : 0 < Fintype.card F ^ ((b - 1) * n) *
        bSymbolBallVolume b (Fintype.card F) n (d - 1) :=
      Nat.mul_pos (pow_pos hq _) (bSymbolBallVolume_pos b hq n (d - 1))
    exact_mod_cast hpow_pos.trans_le hvol
  have hvol_real : (Fintype.card F : ℝ) ^ ((b - 1) * n) *
      (bSymbolBallVolume b (Fintype.card F) n (d - 1) : ℝ) ≤
      ∑ i ∈ Finset.range d, (n.choose i : ℝ) * ((Fintype.card F : ℝ) ^ b - 1) ^ i := by
    rw [hsum_eq]
    exact_mod_cast hvol
  have hbn : (b - 1) * n + n = b * n := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hdiv_le : (Fintype.card F : ℝ) ^ (b * n) /
      ∑ i ∈ Finset.range d, (n.choose i : ℝ) * ((Fintype.card F : ℝ) ^ b - 1) ^ i ≤
      (Fintype.card F : ℝ) ^ n / (bSymbolBallVolume b (Fintype.card F) n (d - 1) : ℝ) := by
    rw [div_le_div_iff₀ hsum_pos hV_pos, ← hbn, pow_add]
    calc
      (Fintype.card F : ℝ) ^ ((b - 1) * n) * (Fintype.card F : ℝ) ^ n *
          (bSymbolBallVolume b (Fintype.card F) n (d - 1) : ℝ)
        = (Fintype.card F : ℝ) ^ n *
            ((Fintype.card F : ℝ) ^ ((b - 1) * n) *
              (bSymbolBallVolume b (Fintype.card F) n (d - 1) : ℝ)) := by ring
      _ ≤ (Fintype.card F : ℝ) ^ n *
            ∑ i ∈ Finset.range d, (n.choose i : ℝ) * ((Fintype.card F : ℝ) ^ b - 1) ^ i :=
        mul_le_mul_of_nonneg_left hvol_real (by positivity)
  exact hdiv_le.trans (cor_gilbert_repaired F hd1)

/-- **Example `\label{gvexamlple}` verification and refutation of `$A_3(10, 8, 2) = 23$`**:
1. The ratio `2^{30} / ∑ i ∈ range 8, C(10, i) * 7^i` lies strictly between `8` and `9`
   (`8.368...`).
2. The explicit `[10, 5]_2` linear code `C` generated by the five given basis vectors has
   dimension `5`, cardinality `32`, and exact `3`-symbol minimum distance `8`, yielding
   `32 ≤ maxBSymbolCodeCard 3 2 10 8`, hence `9 ≤ maxBSymbolCodeCard 3 2 10 8` and
   `maxBSymbolCodeCard 3 2 10 8 ≠ 23`. -/
theorem example_gv :
    (8 < (2 : ℝ) ^ 30 / ∑ i ∈ Finset.range 8, (Nat.choose 10 i : ℝ) * 7 ^ i ∧
      (2 : ℝ) ^ 30 / ∑ i ∈ Finset.range 8, (Nat.choose 10 i : ℝ) * 7 ^ i < 9) ∧
      (let g₀ : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 1, 0, 0, 1, 0, 1]
       let g₁ : Fin 10 → ZMod 2 := ![0, 0, 0, 1, 0, 0, 1, 0, 1, 0]
       let g₂ : Fin 10 → ZMod 2 := ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1]
       let g₃ : Fin 10 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 1, 1, 1, 0]
       let g₄ : Fin 10 → ZMod 2 := ![1, 0, 0, 0, 0, 1, 0, 0, 1, 0]
       let basis : Fin 5 → Fin 10 → ZMod 2 := ![g₀, g₁, g₂, g₃, g₄]
       let C : LinearCode (ZMod 2) (Fin 10) := Submodule.span (ZMod 2) (Set.range basis)
       Module.finrank (ZMod 2) C = 5 ∧
         Nat.card C = 32 ∧
         bSymbolMinDist 3 (C : Set (Fin 10 → ZMod 2)) = 8) ∧
      32 ≤ maxBSymbolCodeCard 3 2 10 8 ∧
      9 ≤ maxBSymbolCodeCard 3 2 10 8 ∧
      maxBSymbolCodeCard 3 2 10 8 ≠ 23 := by
  have hnum : 8 < (2 : ℝ) ^ 30 / ∑ i ∈ Finset.range 8, (Nat.choose 10 i : ℝ) * 7 ^ i ∧
      (2 : ℝ) ^ 30 / ∑ i ∈ Finset.range 8, (Nat.choose 10 i : ℝ) * 7 ^ i < 9 := by
    have hsum : (∑ i ∈ Finset.range 8, (Nat.choose 10 i : ℝ) * 7 ^ i) = 128314460 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.choose]
    rw [hsum]
    constructor <;> norm_num
  let g₀ : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 1, 0, 0, 1, 0, 1]
  let g₁ : Fin 10 → ZMod 2 := ![0, 0, 0, 1, 0, 0, 1, 0, 1, 0]
  let g₂ : Fin 10 → ZMod 2 := ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1]
  let g₃ : Fin 10 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 1, 1, 1, 0]
  let g₄ : Fin 10 → ZMod 2 := ![1, 0, 0, 0, 0, 1, 0, 0, 1, 0]
  let basis : Fin 5 → Fin 10 → ZMod 2 := ![g₀, g₁, g₂, g₃, g₄]
  let C : LinearCode (ZMod 2) (Fin 10) := Submodule.span (ZMod 2) (Set.range basis)
  let enc : (Fin 5 → ZMod 2) → (Fin 10 → ZMod 2) := fun a ↦ ∑ i : Fin 5, a i • basis i
  have henc_inj : Function.Injective enc := by
    intro a b hab
    ext i
    fin_cases i
    · have h4 := congrFun hab 4
      simpa [enc, basis, g₀, g₁, g₂, g₃, g₄, Fin.sum_univ_five] using h4
    · have h3 := congrFun hab 3
      simpa [enc, basis, g₀, g₁, g₂, g₃, g₄, Fin.sum_univ_five] using h3
    · have h2 := congrFun hab 2
      simpa [enc, basis, g₀, g₁, g₂, g₃, g₄, Fin.sum_univ_five] using h2
    · have h1 := congrFun hab 1
      simpa [enc, basis, g₀, g₁, g₂, g₃, g₄, Fin.sum_univ_five] using h1
    · have h0 := congrFun hab 0
      simpa [enc, basis, g₀, g₁, g₂, g₃, g₄, Fin.sum_univ_five] using h0
  have hli : LinearIndependent (ZMod 2) basis := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
    have h0 : enc 0 = 0 := by simp [enc]
    exact congrFun (henc_inj (ha.trans h0.symm)) i
  have hfin : Module.finrank (ZMod 2) C = 5 := by
    rw [show C = Submodule.span (ZMod 2) (Set.range basis) from rfl, finrank_span_eq_card hli,
      Fintype.card_fin]
  have hcardC : Nat.card C = 32 := by
    have hlin : Nat.card C = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) C :=
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
    rw [hlin, hfin, Nat.card_eq_fintype_card, ZMod.card 2]
    norm_num
  have hg₀ : g₀ ∈ C := Submodule.subset_span ⟨0, rfl⟩
  have hg₀_ne : g₀ ≠ 0 := by decide
  have hC_ne : C ≠ ⊥ := fun h ↦ hg₀_ne (by simpa [h] using hg₀)
  have hwt_enc : ∀ a : Fin 5 → ZMod 2, a ≠ 0 → 8 ≤ bSymbolWeight 3 (enc a) := by decide
  have hmin : bSymbolMinDist 3 (C : Set (Fin 10 → ZMod 2)) = 8 := by
    refine le_antisymm ?_ ?_
    · exact (bSymbolMinDist_le_bSymbolWeight 3 hg₀ hg₀_ne).trans_eq (by decide)
    · rw [le_bSymbolMinDist_iff_bSymbolWeight 3 hC_ne]
      intro x hx hx0
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨a, rfl⟩ := hx
      have ha0 : a ≠ 0 := fun h ↦ hx0 (by simp [h])
      exact hwt_enc a ha0
  let Cfin : Finset (Fin 10 → ZMod 2) := Finset.univ.image enc
  have hCfin_card : Cfin.card = 32 := by
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card 2]
    norm_num
  have hCfin_sub : (Cfin : Set (Fin 10 → ZMod 2)) ⊆ (C : Set (Fin 10 → ZMod 2)) := by
    rintro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
    exact Submodule.sum_mem C fun i _ ↦ C.smul_mem (a i) (Submodule.subset_span ⟨i, rfl⟩)
  have h32 : 32 ≤ maxBSymbolCodeCard 3 2 10 8 := by
    have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hdist : ∀ x ∈ Cfin, ∀ y ∈ Cfin, x ≠ y → 8 ≤ bSymbolDist 3 x y := by
      intro x hx y hy hxy
      exact hmin.symm.le.trans (bSymbolMinDist_le (hCfin_sub hx) (hCfin_sub hy) hxy)
    have hle := card_le_maxBSymbolCodeCard_over_field (b := 3) (n := 10) (d := 8) hdist
    rw [hCfin_card, hq] at hle
    exact hle
  exact ⟨hnum, ⟨hfin, hcardC, hmin⟩, h32, by omega, by omega⟩

end GilbertBoundAndErratum

/-! ### 7. Elias bound (`\label{elias}`) -/

section EliasBound

/-- **Elias bound for $b$-symbol distance** (`\label{elias}`) over a finite field `F`: for
`1 ≤ b`, `0 < n`, `r = 1 - q^{-b}` (`q = Fintype.card F`), `w ≤ r * n`, and
`0 < w^2 - 2 * r * n * w + r * n * d`,
`A_b(n, d, q) ≤ (r * n * d / (w^2 - 2 * r * n * w + r * n * d)) *
(q^{b * n} / ∑ i ∈ range (w + 1), C(n, i) * (q^b - 1)^i)`. -/
theorem cor_elias (F : Type*) [Field F] [Fintype F] {b n d w : ℕ}
    (hb : 1 ≤ b) (hn : 0 < n)
    (hwr : (w : ℝ) ≤ (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n)
    (hden : 0 < (w : ℝ) ^ 2 - 2 * (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n * w +
      (1 - (Fintype.card F : ℝ) ^ (-(b : ℤ))) * n * d) :
    let q := Fintype.card F
    let r : ℝ := 1 - (q : ℝ) ^ (-(b : ℤ))
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      (r * n * d / ((w : ℝ) ^ 2 - 2 * r * n * w + r * n * d)) *
        ((q : ℝ) ^ (b * n) /
          ∑ i ∈ Finset.range (w + 1), (n.choose i : ℝ) * ((q : ℝ) ^ b - 1) ^ i) := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
  dsimp only
  rw [← cast_hammingBallVolume_pow hq1 b n w]
  exact maxBSymbolCodeCard_elias_le hb hn hq2 hwr hden

end EliasBound

end Papers.arxiv_2504_10088
