module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Tiago M. L. de Veras, Ruy
   J. G. B. de Queiroz, Anjolina G. de Oliveira, "Computational Paths Form a Weak ω-Groupoid",
   arXiv:2512.00657, https://arxiv.org/abs/2512.00657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00657.Operations

/-!
# Coherence Laws, Higher Coherences, Main Theorem, and Identity-Type Comparison

Coherence laws, pentagon, triangle, interchange, main theorem, comparison with the identity-type
weak ω-groupoid, and non-vacuity witnesses (`arXiv:2512.00657`, Sections 6 and 7):

## Main definitions

* `Papers.arxiv_2512_00657.computationalPathOmegaGroupoid`: The full weak ω-groupoid structure
  on computational paths over any type `A : Type u` (`main.tex:1134-1158`, Theorem `thm:main`).
* `Papers.arxiv_2512_00657.identityTypeOmegaGroupoid`: The traditional identity-type weak
  ω-groupoid on `A : Type u` used in the comparison theorem (`main.tex:1177-1186`).
* `Papers.arxiv_2512_00657.Cell2Quot`: Quotient of 2-cells `Cell2 p q` by 3-cell equivalence.

## Main results

* `Papers.arxiv_2512_00657.assocCoherence`, `leftUnitCoherence`, `rightUnitCoherence`,
  `leftInvCoherence`, `rightInvCoherence`, `doubleSymmCoherence`: Coherence witnesses at every
  dimension `n ≥ 0` (`main.tex:848-993`, Theorems `thm:assoc` through Double Symmetry).
* `Papers.arxiv_2512_00657.pentagonCoherence`, `triangleCoherence`, `interchangeCoherence`,
  and `interchangeHcompCoherenceFibre`: Explicit 3-cell coherences (`main.tex:1048-1109`,
  Theorems `thm:pentagon`, `thm:triangle`, `thm:interchange`).
* `Papers.arxiv_2512_00657.computational_paths_form_weak_omega_groupoid`: Main theorem
  verifying all 8 defining properties (`main.tex:1134-1158`, Theorem `thm:main`).
* `Papers.arxiv_2512_00657.comparison_with_identity_omega_groupoid`: Comparison theorem across
  dimensions 0, 1, 2, and `≥ 3` (`main.tex:1177-1194`, Theorem `thm:comparison`).
* `Papers.arxiv_2512_00657.nonvacuity_computational_path_omega_groupoid`: Concrete
  non-degenerate witness on `ℤ` verifying nontrivial 0-, 1-, 2-, 3-, 4-, and 5-cells.
-/

namespace Papers.arxiv_2512_00657

public section

universe u

/-! ### Section 6: Coherence Laws at All Dimensions (`main.tex:840-994`) -/

/-- Associativity coherence at every dimension `n ≥ 0` (`main.tex:848-879`, Theorem `thm:assoc`):
for composable `(n + 1)`-cells `f, g, h`, constructs an `(n + 2)`-cell
`α_{f,g,h} : (f ∘ g) ∘ h → f ∘ (g ∘ h)` using `▷_{tt}` at dimension 1 and `vcomp_assoc` at
higher dimensions. -/
@[expose]
def assocCoherence {A : Type u} (n : ℕ) (f g h : Cell (n + 1) A)
    (hfg : cellTgt n f = cellSrc n g) (hgh : cellTgt n g = cellSrc n h) :
    { α : Cell (n + 2) A //
      cellSrc (n + 1) α =
        cellComp n (cellComp n f g hfg) h ((tgt_cellComp n f g hfg).trans hgh) ∧
      cellTgt (n + 1) α =
        cellComp n f (cellComp n g h hgh) (hfg.trans (src_cellComp n g h hgh).symm) } := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    rcases g with ⟨b', c, q⟩
    rcases h with ⟨c', d, r⟩
    change b = b' at hfg
    change c = c' at hgh
    cases hfg
    cases hgh
    exact ⟨⟨⟨a, d, .trans (.trans p q) r, .trans p (.trans q r)⟩, Cell2.assoc p q r⟩, rfl, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a₁, b₁, p₁, q₁⟩, d₁⟩
      rcases g with ⟨⟨a₂, b₂, p₂, q₂⟩, d₂⟩
      rcases h with ⟨⟨a₃, b₃, p₃, q₃⟩, d₃⟩
      change (⟨a₁, b₁, q₁⟩ : Cell 1 A) = ⟨a₂, b₂, p₂⟩ at hfg
      change (⟨a₂, b₂, q₂⟩ : Cell 1 A) = ⟨a₃, b₃, p₃⟩ at hgh
      cases hfg
      cases hgh
      exact ⟨⟨⟨⟨a₁, b₁, p₁, q₃⟩, .comp (.comp d₁ d₂) d₃, .comp d₁ (.comp d₂ d₃)⟩,
        .step (.vcomp_assoc d₁ d₂ d₃)⟩, rfl, rfl⟩
    | succ k =>
      rcases f with ⟨⟨b₁, x₁, y₁⟩, c₁⟩
      rcases g with ⟨⟨b₂, x₂, y₂⟩, c₂⟩
      rcases h with ⟨⟨b₃, x₃, y₃⟩, c₃⟩
      change (⟨b₁, y₁⟩ : Cell (k + 2) A) = ⟨b₂, x₂⟩ at hfg
      change (⟨b₂, y₂⟩ : Cell (k + 2) A) = ⟨b₃, x₃⟩ at hgh
      cases hfg
      cases hgh
      exact ⟨⟨⟨⟨b₁, x₁, y₃⟩, .comp (.comp c₁ c₂) c₃, .comp c₁ (.comp c₂ c₃)⟩,
        .step (.vcomp_assoc c₁ c₂ c₃)⟩, rfl, rfl⟩

/-- Left unit coherence at every dimension `n ≥ 0` (`main.tex:883-912`, Theorem `thm:left-unit`):
for any `(n + 1)`-cell `f`, constructs an `(n + 2)`-cell `λ_f : id(src f) ∘ f → f` using
`▷_{tlr}` at dimension 1 and `vcomp_refl_left` at higher dimensions. -/
@[expose]
def leftUnitCoherence {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    { l : Cell (n + 2) A //
      cellSrc (n + 1) l =
        cellComp n (cellId n (cellSrc n f)) f (tgt_cellId n (cellSrc n f)) ∧
      cellTgt (n + 1) l = f } := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    exact ⟨⟨⟨a, b, .trans (.refl a) p, p⟩, Cell2.lunit p⟩, rfl, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a, b, p, q⟩, d⟩
      exact ⟨⟨⟨⟨a, b, p, q⟩, .comp (.refl p) d, d⟩, .step (.vcomp_refl_left d)⟩, rfl, rfl⟩
    | succ k =>
      rcases f with ⟨⟨b, x, y⟩, c⟩
      exact ⟨⟨⟨⟨b, x, y⟩, .comp (.refl x) c, c⟩, .step (.vcomp_refl_left c)⟩, rfl, rfl⟩

/-- Right unit coherence at every dimension `n ≥ 0` (`main.tex:914-932`,
Theorem `thm:right-unit`): for any `(n + 1)`-cell `f`, constructs an `(n + 2)`-cell
`ϱ_f : f ∘ id(tgt f) → f` using `▷_{trr}` at dimension 1 and `vcomp_refl_right` at higher
dimensions. -/
@[expose]
def rightUnitCoherence {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    { r : Cell (n + 2) A //
      cellSrc (n + 1) r =
        cellComp n f (cellId n (cellTgt n f)) (src_cellId n (cellTgt n f)).symm ∧
      cellTgt (n + 1) r = f } := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    exact ⟨⟨⟨a, b, .trans p (.refl b), p⟩, Cell2.runit p⟩, rfl, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a, b, p, q⟩, d⟩
      exact ⟨⟨⟨⟨a, b, p, q⟩, .comp d (.refl q), d⟩, .step (.vcomp_refl_right d)⟩, rfl, rfl⟩
    | succ k =>
      rcases f with ⟨⟨b, x, y⟩, c⟩
      exact ⟨⟨⟨⟨b, x, y⟩, .comp c (.refl y), c⟩, .step (.vcomp_refl_right c)⟩, rfl, rfl⟩

/-- Left inverse coherence at every dimension `n ≥ 0` (`main.tex:936-960`,
Theorem `thm:left-inv`): for any `(n + 1)`-cell `f`, constructs an `(n + 2)`-cell
`ι_{L,f} : inv(f) ∘ f → id(tgt f)` using `▷_{tsr}` at dimension 1 and `vcomp_inv_left` at
higher dimensions. -/
@[expose]
def leftInvCoherence {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    { ιL : Cell (n + 2) A //
      cellSrc (n + 1) ιL = cellComp n (cellInv n f) f (tgt_cellInv n f) ∧
      cellTgt (n + 1) ιL = cellId n (cellTgt n f) } := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    exact ⟨⟨⟨b, b, .trans (.symm p) p, .refl b⟩, Cell2.linv p⟩, rfl, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a, b, p, q⟩, d⟩
      exact ⟨⟨⟨⟨a, b, q, q⟩, .comp (.inv d) d, .refl q⟩, .step (.vcomp_inv_left d)⟩, rfl, rfl⟩
    | succ k =>
      rcases f with ⟨⟨b, x, y⟩, c⟩
      exact ⟨⟨⟨⟨b, y, y⟩, .comp (.inv c) c, .refl y⟩, .step (.vcomp_inv_left c)⟩, rfl, rfl⟩

/-- Right inverse coherence at every dimension `n ≥ 0` (`main.tex:962-980`,
Theorem `thm:right-inv`): for any `(n + 1)`-cell `f`, constructs an `(n + 2)`-cell
`ι_{R,f} : f ∘ inv(f) → id(src f)` using `▷_{tr}` at dimension 1 and `vcomp_inv_right` at
higher dimensions. -/
@[expose]
def rightInvCoherence {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    { ιR : Cell (n + 2) A //
      cellSrc (n + 1) ιR = cellComp n f (cellInv n f) (src_cellInv n f).symm ∧
      cellTgt (n + 1) ιR = cellId n (cellSrc n f) } := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    exact ⟨⟨⟨a, a, .trans p (.symm p), .refl a⟩, Cell2.rinv p⟩, rfl, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a, b, p, q⟩, d⟩
      exact ⟨⟨⟨⟨a, b, p, p⟩, .comp d (.inv d), .refl p⟩, .step (.vcomp_inv_right d)⟩, rfl, rfl⟩
    | succ k =>
      rcases f with ⟨⟨b, x, y⟩, c⟩
      exact ⟨⟨⟨⟨b, x, x⟩, .comp c (.inv c), .refl x⟩, .step (.vcomp_inv_right c)⟩, rfl, rfl⟩

/-- Double symmetry coherence at every dimension `n ≥ 0` (`main.tex:984-993`,
Theorem: Double Symmetry): for any `(n + 1)`-cell `f`, constructs an `(n + 2)`-cell
`inv(inv(f)) → f` using `▷_{ss}` at dimension 1 and `inv_inv` at higher dimensions. -/
def doubleSymmCoherence {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    { δ : Cell (n + 2) A //
      cellSrc (n + 1) δ = cellInv n (cellInv n f) ∧ cellTgt (n + 1) δ = f } := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    exact ⟨⟨⟨a, b, .symm (.symm p), p⟩, Cell2.doubleSymm p⟩, rfl, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a, b, p, q⟩, d⟩
      exact ⟨⟨⟨⟨a, b, p, q⟩, .inv (.inv d), d⟩, .step (.inv_inv d)⟩, rfl, rfl⟩
    | succ k =>
      rcases f with ⟨⟨b, x, y⟩, c⟩
      exact ⟨⟨⟨⟨b, x, y⟩, .inv (.inv c), c⟩, .step (.inv_inv c)⟩, rfl, rfl⟩

/-! ### Section 6.1–6.4: Whiskering, Pentagon, Triangle, and Interchange Coherences -/

/-- Right whiskering equals horizontal composition with an identity 2-cell up to a 3-cell
(`main.tex:1035-1042`, Remark: Whiskering as Horizontal Composition). -/
@[expose]
def whiskerRight_hcomp_coherence {A : Type u} {a b c : A} {f f' : Path a b}
    (α : Cell2 f f') (g : Path b c) :
    Cell3 (Cell2.hcomp α (.refl g)) (α.whiskerRight g) :=
  .step (.vcomp_refl_right (α.whiskerRight g))

/-- Left whiskering equals horizontal composition with an identity 2-cell up to a 3-cell
(`main.tex:1035-1042`, Remark: Whiskering as Horizontal Composition). -/
@[expose]
def whiskerLeft_hcomp_coherence {A : Type u} {z a b : A} (h : Path z a)
    {f f' : Path a b} (α : Cell2 f f') :
    Cell3 (Cell2.hcomp (.refl h) α) (α.whiskerLeft h) :=
  .step (.vcomp_refl_left (α.whiskerLeft h))

/-- Pentagon coherence at fibrewise level (`main.tex:1048-1067`, Theorem `thm:pentagon`):
for composable paths `f, g, h, k`, constructs the 3-cell `π_{f,g,h,k}` connecting
`pentagonLeft f g h k` to `pentagonRight f g h k`. -/
@[expose]
def pentagonCoherenceFibre {A : Type u} {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Cell3 (Cell2.pentagonLeft f g h k) (Cell2.pentagonRight f g h k) :=
  .step (.pentagon f g h k)

/-- Triangle coherence at fibrewise level (`main.tex:1073-1092`, Theorem `thm:triangle`):
for composable paths `f, g`, constructs the 3-cell `θ_{f,g}` connecting
`triangleLeft f g` to `triangleRight f g`. -/
@[expose]
def triangleCoherenceFibre {A : Type u} {a b c : A} (f : Path a b) (g : Path b c) :
    Cell3 (Cell2.triangleLeft f g) (Cell2.triangleRight f g) :=
  .step (.triangle f g)

/-- Interchange law at fibrewise level (`main.tex:1098-1109`, Theorem `thm:interchange`):
for 2-cells `α : Cell2 f f'` and `β : Cell2 g g'`, constructs the 3-cell connecting
`whiskerRight(α, g) ∘ whiskerLeft(f', β)` to `whiskerLeft(f, β) ∘ whiskerRight(α, g')`. -/
@[expose]
def interchangeCoherenceFibre {A : Type u} {a b c : A}
    {f f' : Path a b} {g g' : Path b c} (α : Cell2 f f') (β : Cell2 g g') :
    Cell3 (Cell2.interchangeLeft α β) (Cell2.interchangeRight α β) :=
  .step (.interchange α β)

/-- Interchange law stated directly in terms of horizontal composition with identity 2-cells
(`main.tex:1102`): `(α ⋆_h id_g) ∘ (id_{f'} ⋆_h β) → (id_f ⋆_h β) ∘ (α ⋆_h id_{g'})`. -/
@[expose]
def interchangeHcompCoherenceFibre {A : Type u} {a b c : A}
    {f f' : Path a b} {g g' : Path b c} (α : Cell2 f f') (β : Cell2 g g') :
    Cell3 (.comp (Cell2.hcomp α (.refl g)) (Cell2.hcomp (.refl f') β))
      (.comp (Cell2.hcomp (.refl f) β) (Cell2.hcomp α (.refl g'))) :=
  let s₁ : Cell3 (.comp (Cell2.hcomp α (.refl g)) (Cell2.hcomp (.refl f') β))
      (.comp (α.whiskerRight g) (Cell2.hcomp (.refl f') β)) :=
    .step (.whiskerRight (.vcomp_refl_right (α.whiskerRight g)) (Cell2.hcomp (.refl f') β))
  let s₂ : Cell3 (.comp (α.whiskerRight g) (Cell2.hcomp (.refl f') β))
      (Cell2.interchangeLeft α β) :=
    .step (.whiskerLeft (α.whiskerRight g) (.vcomp_refl_left (β.whiskerLeft f')))
  let s₃ : Cell3 (Cell2.interchangeLeft α β) (Cell2.interchangeRight α β) :=
    interchangeCoherenceFibre α β
  let s₄ : Cell3 (Cell2.interchangeRight α β)
      (.comp (Cell2.hcomp (.refl f) β) (α.whiskerRight g')) :=
    .inv (.step (.whiskerRight (.vcomp_refl_left (β.whiskerLeft f)) (α.whiskerRight g')))
  let s₅ : Cell3 (.comp (Cell2.hcomp (.refl f) β) (α.whiskerRight g'))
      (.comp (Cell2.hcomp (.refl f) β) (Cell2.hcomp α (.refl g'))) :=
    .inv (.step (.whiskerLeft (Cell2.hcomp (.refl f) β) (.vcomp_refl_right (α.whiskerRight g'))))
  .comp (.comp (.comp (.comp s₁ s₂) s₃) s₄) s₅

/-- Weak ω-precategory of computational paths on a type `A`. -/
@[expose]
def computationalPathPreCategory (A : Type u) : WeakOmegaPreCategory.{u} where
  toGlobularSet := computationalPathGlobularSet A
  idCell := cellId
  src_idCell := src_cellId
  tgt_idCell := tgt_cellId
  compCell := cellComp
  src_compCell := src_cellComp
  tgt_compCell := tgt_cellComp
  assoc := assocCoherence
  leftUnit := leftUnitCoherence
  rightUnit := rightUnitCoherence
  whiskerLeft := cellWhiskerLeft
  src_whiskerLeft := src_cellWhiskerLeft
  tgt_whiskerLeft := tgt_cellWhiskerLeft
  whiskerRight := cellWhiskerRight
  src_whiskerRight := src_cellWhiskerRight
  tgt_whiskerRight := tgt_cellWhiskerRight

/-- Bundled pentagon coherence 3-cell for composable 1-cells (`main.tex:1048-1067`,
Theorem `thm:pentagon`). -/
def pentagonCoherence {A : Type u} (f g h k : Cell 1 A)
    (hfg : cellTgt 0 f = cellSrc 0 g) (hgh : cellTgt 0 g = cellSrc 0 h)
    (hhk : cellTgt 0 h = cellSrc 0 k) :
    { π : Cell 3 A //
      cellSrc 2 π = (computationalPathPreCategory A).pentagonLeft f g h k hfg hgh hhk ∧
      cellTgt 2 π = (computationalPathPreCategory A).pentagonRight f g h k hfg hgh hhk } := by
  rcases f with ⟨a, b, p⟩
  rcases g with ⟨b', c, q⟩
  rcases h with ⟨c', d, r⟩
  rcases k with ⟨d', e, s⟩
  change b = b' at hfg
  change c = c' at hgh
  change d = d' at hhk
  cases hfg
  cases hgh
  cases hhk
  exact ⟨⟨⟨⟨a, e, .trans (.trans (.trans p q) r) s, .trans p (.trans q (.trans r s))⟩,
    Cell2.pentagonLeft p q r s, Cell2.pentagonRight p q r s⟩,
    pentagonCoherenceFibre p q r s⟩, rfl, rfl⟩

/-- Bundled triangle coherence 3-cell for composable 1-cells (`main.tex:1073-1092`,
Theorem `thm:triangle`). -/
def triangleCoherence {A : Type u} (f g : Cell 1 A) (hfg : cellTgt 0 f = cellSrc 0 g) :
    { θ : Cell 3 A //
      cellSrc 2 θ = (computationalPathPreCategory A).triangleLeft f g hfg ∧
      cellTgt 2 θ = (computationalPathPreCategory A).triangleRight f g hfg } := by
  rcases f with ⟨a, b, p⟩
  rcases g with ⟨b', c, q⟩
  change b = b' at hfg
  cases hfg
  exact ⟨⟨⟨⟨a, c, .trans (.trans p (.refl b)) q, .trans p q⟩,
    Cell2.triangleLeft p q, Cell2.triangleRight p q⟩,
    triangleCoherenceFibre p q⟩, rfl, rfl⟩

/-- Bundled interchange 3-cell for horizontally composable 2-cells (`main.tex:1098-1109`,
Theorem `thm:interchange`). -/
def interchangeCoherence {A : Type u} (α β : Cell 2 A)
    (hc : cellTgt 0 (cellSrc 1 α) = cellSrc 0 (cellSrc 1 β)) :
    { ι : Cell 3 A //
      cellSrc 2 ι = (computationalPathPreCategory A).interchangeLeft α β hc ∧
      cellTgt 2 ι = (computationalPathPreCategory A).interchangeRight α β hc } := by
  rcases α with ⟨⟨a, b, f, f'⟩, d₁⟩
  rcases β with ⟨⟨b', c, g, g'⟩, d₂⟩
  change b = b' at hc
  cases hc
  exact ⟨⟨⟨⟨a, c, .trans f g, .trans f' g'⟩,
    Cell2.interchangeLeft d₁ d₂, Cell2.interchangeRight d₁ d₂⟩,
    interchangeCoherenceFibre d₁ d₂⟩, rfl, rfl⟩

/-! ### Section 7: Main Theorem (`main.tex:1134-1172`, Theorem `thm:main`) -/

/-- Weak ω-category of computational paths on any type `A`. -/
@[expose]
def computationalPathOmegaCategory (A : Type u) : WeakOmegaCategory.{u} where
  toWeakOmegaPreCategory := computationalPathPreCategory A
  pentagon := pentagonCoherence
  triangle := triangleCoherence
  interchange := interchangeCoherence
  contract := contractibility_ge_three

/-- **Main Theorem (`main.tex:1134-1158`, Theorem `thm:main`)**: For any type `A : Type u`,
the computational paths on `A` form a weak ω-groupoid with cell types `Cell n A`, globular
identities, groupoid operations (identity, composition, inverse), explicit coherence witnesses
(associativity, unit laws, inverse laws, double symmetry), higher coherences (pentagon,
triangle, interchange), and derived contractibility at all dimensions `≥ 3`. -/
@[expose]
def computationalPathOmegaGroupoid (A : Type u) : WeakOmegaGroupoid.{u} where
  toWeakOmegaCategory := computationalPathOmegaCategory A
  invCell := cellInv
  src_invCell := src_cellInv
  tgt_invCell := tgt_cellInv
  leftInv := leftInvCoherence
  rightInv := rightInvCoherence
  doubleInv := doubleSymmCoherence

/-- Explicit verification of all 8 defining properties of Theorem `thm:main`
(`main.tex:1134-1158`) for `computationalPathOmegaGroupoid A`. -/
theorem computational_paths_form_weak_omega_groupoid (A : Type u) :
    let G := computationalPathOmegaGroupoid A
    (G.Cell 0 = A) ∧
    (∀ n c, G.src n (G.src (n + 1) c) = G.src n (G.tgt (n + 1) c) ∧
      G.tgt n (G.src (n + 1) c) = G.tgt n (G.tgt (n + 1) c)) ∧
    (∀ n c, G.src n (G.idCell n c) = c ∧ G.tgt n (G.idCell n c) = c) ∧
    (∀ n f g h, G.src n (G.compCell n f g h) = G.src n f ∧
      G.tgt n (G.compCell n f g h) = G.tgt n g) ∧
    (∀ n f, G.src n (G.invCell n f) = G.tgt n f ∧ G.tgt n (G.invCell n f) = G.src n f) ∧
    (∀ n c₁ c₂, G.src (n + 1) c₁ = G.src (n + 1) c₂ → G.tgt (n + 1) c₁ = G.tgt (n + 1) c₂ →
      ∃ χ : G.Cell (n + 3), G.src (n + 2) χ = c₁ ∧ G.tgt (n + 2) χ = c₂) := by
  intro G
  refine ⟨rfl, fun n c ↦ ⟨G.globular_src n c, G.globular_tgt n c⟩,
    fun n c ↦ ⟨G.src_idCell n c, G.tgt_idCell n c⟩,
    fun n f g h ↦ ⟨G.src_compCell n f g h, G.tgt_compCell n f g h⟩,
    fun n f ↦ ⟨G.src_invCell n f, G.tgt_invCell n f⟩,
    fun n c₁ c₂ hs ht ↦ let ⟨χ, hχ⟩ := G.contract n c₁ c₂ hs ht; ⟨χ, hχ⟩⟩

/-! ### Section 7.1: Comparison with Identity Type ω-Groupoid (`main.tex:1174-1194`) -/

/-- Recursive `n`-cell tower of the identity-type ω-groupoid on `A : Type u` (`main.tex:1177`):
0-cells are elements of `A`, and `(n + 1)`-cells are bundled propositional equalities between
`n`-cells. -/
@[expose]
def IdCell : ℕ → Type u → Type u
  | 0, A => A
  | n + 1, A => Σ x y : IdCell n A, PLift (x = y)

/-- Source map on `IdCell`. -/
@[expose]
def idCellSrc {A : Type u} (n : ℕ) : IdCell (n + 1) A → IdCell n A
  | ⟨x, _, _⟩ => x

/-- Target map on `IdCell`. -/
@[expose]
def idCellTgt {A : Type u} (n : ℕ) : IdCell (n + 1) A → IdCell n A
  | ⟨_, y, _⟩ => y

/-- Identity `(n + 1)`-cell in `IdCell`. -/
@[expose]
def idCellId {A : Type u} (n : ℕ) (x : IdCell n A) : IdCell (n + 1) A :=
  ⟨x, x, ⟨rfl⟩⟩

/-- Composition of composable `(n + 1)`-cells in `IdCell`. -/
@[expose]
def idCellComp {A : Type u} (n : ℕ) :
    (f g : IdCell (n + 1) A) → idCellTgt n f = idCellSrc n g → IdCell (n + 1) A
  | ⟨x, _, ⟨h₁⟩⟩, ⟨_, z, ⟨h₂⟩⟩, h => ⟨x, z, ⟨h₁.trans (h.trans h₂)⟩⟩

/-- Inverse of an `(n + 1)`-cell in `IdCell`. -/
@[expose]
def idCellInv {A : Type u} (n : ℕ) : IdCell (n + 1) A → IdCell (n + 1) A
  | ⟨x, y, ⟨h⟩⟩ => ⟨y, x, ⟨h.symm⟩⟩

/-- Parallel cells in `IdCell (n + 1) A` are propositionally equal by proof irrelevance of `Eq`. -/
theorem idCell_parallel_eq {A : Type u} {n : ℕ} {c₁ c₂ : IdCell (n + 1) A}
    (hs : idCellSrc n c₁ = idCellSrc n c₂) (ht : idCellTgt n c₁ = idCellTgt n c₂) :
    c₁ = c₂ := by
  rcases c₁ with ⟨x₁, y₁, ⟨h₁⟩⟩
  rcases c₂ with ⟨x₂, y₂, ⟨h₂⟩⟩
  dsimp only [idCellSrc, idCellTgt] at hs ht
  subst hs
  subst ht
  rfl

/-- Weak ω-precategory of the identity-type ω-groupoid on `A`. -/
@[expose]
def identityTypePreCategory (A : Type u) : WeakOmegaPreCategory.{u} where
  Cell := fun n ↦ IdCell n A
  src := idCellSrc
  tgt := idCellTgt
  globular_src := fun n ⟨_, _, ⟨h⟩⟩ ↦ _root_.congrArg (idCellSrc n) h
  globular_tgt := fun n ⟨_, _, ⟨h⟩⟩ ↦ _root_.congrArg (idCellTgt n) h
  idCell := idCellId
  src_idCell := fun _ _ ↦ rfl
  tgt_idCell := fun _ _ ↦ rfl
  compCell := idCellComp
  src_compCell := fun _ ⟨_, _, ⟨_⟩⟩ ⟨_, _, ⟨_⟩⟩ _ ↦ rfl
  tgt_compCell := fun _ ⟨_, _, ⟨_⟩⟩ ⟨_, _, ⟨_⟩⟩ _ ↦ rfl
  assoc := fun _ f g h hfg hgh ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq (by cases f; cases g; cases h; rfl)
      (by cases f; cases g; cases h; rfl)⟩⟩, rfl, rfl⟩
  leftUnit := fun _ f ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq (by cases f; rfl) (by cases f; rfl)⟩⟩, rfl, rfl⟩
  rightUnit := fun _ f ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq (by cases f; rfl) (by cases f; rfl)⟩⟩, rfl, rfl⟩
  whiskerLeft := fun h α hc ↦
    ⟨idCellComp 0 h (idCellSrc 1 α) hc,
      idCellComp 0 h (idCellTgt 1 α) (hc.trans (_root_.congrArg (idCellSrc 0) α.2.2.down)),
      ⟨by
        rcases h with ⟨a, b, ⟨hh⟩⟩
        rcases α with ⟨x, y, ⟨hα⟩⟩
        cases hα
        rfl⟩⟩
  src_whiskerLeft := fun _ _ _ ↦ rfl
  tgt_whiskerLeft := fun _ _ _ ↦ rfl
  whiskerRight := fun α g hc ↦
    ⟨idCellComp 0 (idCellSrc 1 α) g hc,
      idCellComp 0 (idCellTgt 1 α) g
        ((_root_.congrArg (idCellTgt 0) α.2.2.down).symm.trans hc),
      ⟨by
        rcases α with ⟨x, y, ⟨hα⟩⟩
        rcases g with ⟨b', c, ⟨hg⟩⟩
        cases hα
        rfl⟩⟩
  src_whiskerRight := fun _ _ _ ↦ rfl
  tgt_whiskerRight := fun _ _ _ ↦ rfl

/-- The identity-type weak ω-groupoid on `A : Type u` (`main.tex:352-354, 1177-1186`). -/
@[expose]
def identityTypeOmegaGroupoid (A : Type u) : WeakOmegaGroupoid.{u} where
  toWeakOmegaPreCategory := identityTypePreCategory A
  pentagon := fun f g h k hfg hgh hhk ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq
      (idCell_parallel_eq
        (by cases f; cases g; cases h; cases k; rfl)
        (by cases f; cases g; cases h; cases k; rfl))
      (idCell_parallel_eq
        (by cases f; cases g; cases h; cases k; rfl)
        (by cases f; cases g; cases h; cases k; rfl))⟩⟩, rfl, rfl⟩
  triangle := fun f g hfg ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq
      (idCell_parallel_eq
        (by cases f; cases g; rfl)
        (by cases f; cases g; rfl))
      (idCell_parallel_eq
        (by cases f; cases g; rfl)
        (by cases f; cases g; rfl))⟩⟩, rfl, rfl⟩
  interchange := fun α β hc ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq
      (by
        rcases α with ⟨⟨_, _, ⟨_⟩⟩, ⟨_, _, ⟨_⟩⟩, ⟨hα⟩⟩
        rcases β with ⟨⟨_, _, ⟨_⟩⟩, ⟨_, _, ⟨_⟩⟩, ⟨hβ⟩⟩
        cases hα
        cases hβ
        rfl)
      (by
        rcases α with ⟨⟨_, _, ⟨_⟩⟩, ⟨_, _, ⟨_⟩⟩, ⟨hα⟩⟩
        rcases β with ⟨⟨_, _, ⟨_⟩⟩, ⟨_, _, ⟨_⟩⟩, ⟨hβ⟩⟩
        cases hα
        cases hβ
        rfl)⟩⟩, rfl, rfl⟩
  contract := fun _ c₁ c₂ hs ht ↦
    ⟨⟨c₁, c₂, ⟨idCell_parallel_eq hs ht⟩⟩, rfl, rfl⟩
  invCell := idCellInv
  src_invCell := fun _ ⟨_, _, ⟨_⟩⟩ ↦ rfl
  tgt_invCell := fun _ ⟨_, _, ⟨_⟩⟩ ↦ rfl
  leftInv := fun _ f ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq (by cases f; rfl) (by cases f; rfl)⟩⟩, rfl, rfl⟩
  rightInv := fun _ f ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq (by cases f; rfl) (by cases f; rfl)⟩⟩, rfl, rfl⟩
  doubleInv := fun _ f ↦
    ⟨⟨_, _, ⟨idCell_parallel_eq (by cases f; rfl) (by cases f; rfl)⟩⟩, rfl, rfl⟩

/-- Setoid on `Cell2 p q` identifying parallel 2-cells connected by a 3-cell. -/
@[expose]
def cell3Setoid {A : Type u} {a b : A} (p q : Path a b) : Setoid (Cell2 p q) where
  r d₁ d₂ := Nonempty (Cell3 d₁ d₂)
  iseqv :=
    ⟨fun d ↦ ⟨.refl d⟩,
     fun ⟨α⟩ ↦ ⟨.inv α⟩,
     fun ⟨α⟩ ⟨β⟩ ↦ ⟨.comp α β⟩⟩

/-- Quotient of 2-cells `Cell2 p q` modulo 3-cell equivalence (`Cell3`). -/
@[expose]
def Cell2Quot {A : Type u} {a b : A} (p q : Path a b) : Type u :=
  Quotient (cell3Setoid p q)

/-- Dimension-1 propositional equivalence between computational paths and propositional equality
(`main.tex:1182, 1189`, Theorem `thm:comparison`, item 1). -/
theorem dim1_propositional_equiv {A : Type u} (a b : A) :
    Nonempty (Path a b) ↔ a = b :=
  ⟨fun ⟨p⟩ ↦ p.toEq, fun h ↦ ⟨Path.ofEq h⟩⟩

/-- Dimension-2 bijection between 3-cell equivalence classes of 2-cells `Cell2Quot p q` and
propositional equality in the path quotient `PathQuot a b` (`main.tex:1183, 1191`,
Theorem `thm:comparison`, item 2). -/
def dim2_bijection {A : Type u} {a b : A} (p q : Path a b) :
    Cell2Quot p q ≃ PLift ((⟦p⟧ : PathQuot a b) = ⟦q⟧) where
  toFun := Quotient.lift (fun d ↦ ⟨Quotient.sound d.toRwEq⟩) (fun _ _ _ ↦ rfl)
  invFun := fun ⟨h⟩ ↦ ⟦canonicalDeriv (Quotient.exact (s := rwEqSetoid a b) h)⟧
  left_inv := by
    intro x
    induction x using Quotient.ind with
    | _ d =>
      apply Quotient.sound
      exact ⟨canonicalCell3
        (canonicalDeriv (Quotient.exact (s := rwEqSetoid a b) (Quotient.sound d.toRwEq))) d⟩
  right_inv := fun ⟨_⟩ ↦ rfl

/-- Dimension-2 characterization tying `Nonempty (Cell2 p q)`, `RwEq p q`, path-quotient
equality `(⟦p⟧ : PathQuot a b) = ⟦q⟧`, and normal-form equality `p.nf = q.nf`. -/
theorem dim2_equiv_summary {A : Type u} {a b : A} (p q : Path a b) :
    (Nonempty (Cell2 p q) ↔ RwEq p q) ∧
    (RwEq p q ↔ (⟦p⟧ : PathQuot a b) = ⟦q⟧) ∧
    (RwEq p q ↔ p.nf = q.nf) :=
  ⟨rwEq_iff_nonempty_cell2.symm,
    ⟨fun h ↦ Quotient.sound h, fun h ↦ Quotient.exact h⟩,
    rwEq_iff_nf_eq⟩

/-- **Comparison Theorem (`main.tex:1177-1194`, Theorem `thm:comparison`)**: Compares
`computationalPathOmegaGroupoid A` with `identityTypeOmegaGroupoid A` at dimensions 0, 1, 2,
and `≥ 3`:
1. At dimension 0, the 0-cell types coincide identically (`A = A`); at dimension 1, computational
   paths and propositional equality are propositionally equivalent (`Nonempty (Path a b) ↔ a = b`)
   via structure-preserving maps `Path.toEq` / `Path.ofEq` (`refl`, `symm`, `trans`).
2. At dimension 2, 3-cell equivalence classes of 2-cells (`Cell2Quot p q`) are in bijection with
   `PLift ((⟦p⟧ : PathQuot a b) = ⟦q⟧)` (and `Nonempty (Cell2 p q) ↔ RwEq p q ↔ ⟦p⟧ = ⟦q⟧`).
3. At every dimension `≥ 3`, both `computationalPathOmegaGroupoid A` and
   `identityTypeOmegaGroupoid A` satisfy Batanin-style contractibility. -/
theorem comparison_with_identity_omega_groupoid (A : Type u) :
    let G := computationalPathOmegaGroupoid A
    let I := identityTypeOmegaGroupoid A
    (G.Cell 0 = I.Cell 0) ∧
    (∀ a b : A, Nonempty (Path a b) ↔ a = b) ∧
    (∀ (a b : A) (p q : Path a b),
      Nonempty (Cell2Quot p q ≃ PLift ((⟦p⟧ : PathQuot a b) = ⟦q⟧))) ∧
    (∀ (n : ℕ) (c₁ c₂ : G.Cell (n + 2)),
      G.src (n + 1) c₁ = G.src (n + 1) c₂ → G.tgt (n + 1) c₁ = G.tgt (n + 1) c₂ →
      ∃ χ : G.Cell (n + 3), G.src (n + 2) χ = c₁ ∧ G.tgt (n + 2) χ = c₂) ∧
    (∀ (n : ℕ) (c₁ c₂ : I.Cell (n + 2)),
      I.src (n + 1) c₁ = I.src (n + 1) c₂ → I.tgt (n + 1) c₁ = I.tgt (n + 1) c₂ →
      ∃ χ : I.Cell (n + 3), I.src (n + 2) χ = c₁ ∧ I.tgt (n + 2) χ = c₂) := by
  intro G I
  refine ⟨rfl, fun a b ↦ dim1_propositional_equiv a b,
    fun _ _ p q ↦ ⟨dim2_bijection p q⟩,
    fun n c₁ c₂ hs ht ↦ let ⟨χ, hχ⟩ := G.contract n c₁ c₂ hs ht; ⟨χ, hχ⟩,
    fun n c₁ c₂ hs ht ↦ let ⟨χ, hχ⟩ := I.contract n c₁ c₂ hs ht; ⟨χ, hχ⟩⟩

/-! ### Non-Degenerate Joint Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness on `ℤ` verifying that `computationalPathOmegaGroupoid ℤ`
is non-vacuous, non-indiscrete, and non-truncated: it exhibits distinct 0-cells (`0 ≠ 1`),
distinct parallel 1-cells with no connecting 2-cell (`atom "beta"` vs `atom "eta"`), distinct
2-cells between rewrite-equivalent paths, explicit pentagon/triangle/interchange 3-cells, and
inhabited 4-cells and 5-cells. -/
theorem nonvacuity_computational_path_omega_groupoid :
    let G := computationalPathOmegaGroupoid ℤ
    (∃ x y : G.Cell 0, x ≠ y) ∧
    (∃ p q : Path (0 : ℤ) 0, p ≠ q ∧ IsEmpty (Cell2 p q)) ∧
    (∃ d₁ d₂ : Cell2 (Path.refl (0 : ℤ)) (Path.refl 0), d₁ ≠ d₂) ∧
    Nonempty (G.Cell 3) ∧ Nonempty (G.Cell 4) ∧ Nonempty (G.Cell 5) := by
  intro G
  let p : Path (0 : ℤ) 0 := .atom "beta" rfl
  let q : Path (0 : ℤ) 0 := .atom "eta" rfl
  let c1 : G.Cell 1 := ⟨0, 0, p⟩
  let c2 : G.Cell 2 := G.idCell 1 c1
  let c3 : G.Cell 3 := (G.pentagon c1 c1 c1 c1 rfl rfl rfl).1
  let c4 : G.Cell 4 := G.idCell 3 c3
  let c5 : G.Cell 5 := G.idCell 4 c4
  refine ⟨⟨(0 : ℤ), (1 : ℤ), Int.zero_ne_one⟩, ?_, cell2_nontrivial (Path.refl (0 : ℤ)),
    ⟨c3⟩, ⟨c4⟩, ⟨c5⟩⟩
  refine ⟨p, q, fun h ↦ ?_, ⟨fun d ↦ ?_⟩⟩
  · have hstr : "beta" = "eta" := by injection h
    exact absurd hstr (by decide)
  have heval : FreeGroup.of "beta" = FreeGroup.of "eta" := rwEq_eval_eq d.toRwEq
  have hword := _root_.congrArg FreeGroup.toWord heval
  simp only [FreeGroup.toWord_of] at hword
  injection hword with hhead _
  injection hhead with hstr _
  exact absurd hstr (by decide)

end

end Papers.arxiv_2512_00657
