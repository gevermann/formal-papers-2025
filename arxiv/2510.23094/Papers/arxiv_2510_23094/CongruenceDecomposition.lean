module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Liu, Heyan Wang, Wenjuan Chen, "The
   completeness and congruences of quasi-Boolean algebras", arXiv:2510.23094v1,
   https://arxiv.org/abs/2510.23094. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Atoms
public import Papers.arxiv_2510_23094.FiniteQB

/-!
# Extending Congruences from the Regular Boolean Subalgebra and Congruence Decomposition

This module formalizes the second half of Section 5 (lines 625–919) of Xiaohao Liu, Heyan Wang,
and Wenjuan Chen, *The completeness and congruences of quasi-Boolean algebras*
(`arXiv:2510.23094v1`), under standard Lean axioms, covering regular-to-full congruence extensions,
atomicity and generation in $\mathrm{Con}(\mathbf{Q})$, structural congruence decompositions on flat
and non-flat quasi-Boolean algebras, and the concrete examples on $\mathbf{4}$, $\mathbf{F}_3$,
$\mathbf{F}_5$, and $\mathbf{6}$.

## Main declarations

* `Papers.arxiv_2510_23094.regularDiagExtCon`, `Papers.arxiv_2510_23094.nonFlatPairRel`,
  `Papers.arxiv_2510_23094.equivalence_nonFlatPairRel`,
  `Papers.arxiv_2510_23094.nonFlatPairCon`,
  `Papers.arxiv_2510_23094.nonFlatPairCon_eq_qbConGen`: extensions $\theta \cup \Delta_Q$ and
  $\theta_{x, y}$ on non-flat `QB`-algebras, covering (`covBy_nonFlatPairCon_of_ne`), atomicity
  (`isAtom_nonFlatPairCon_iff`), counterexamples (`qb4_counterexample_cor5_1_part1_diag`,
  `qb6_counterexample_cor5_1_part1`, `qb4_counterexample_cor5_1_part2`), and sharp generation
  (`eq_regularDiagExtCon_sup_iSup_nonFlatPairCon_iff`).
* `Papers.arxiv_2510_23094.flatPairRel`, `Papers.arxiv_2510_23094.equivalence_flatPairRel`,
  `Papers.arxiv_2510_23094.flatPairCon`, `Papers.arxiv_2510_23094.flatPairCon_eq_qbConGen_iff`,
  `Papers.arxiv_2510_23094.f5_counterexample_remark5_2`,
  `Papers.arxiv_2510_23094.IrregularElem`, `Papers.arxiv_2510_23094.flatDecompCon`: congruence
  $\theta_{x, y}$ and decomposition $\Delta_{\mathscr{R}(Q)} \cup \theta_{\mathscr{IR}(Q)}$ on flat
  `QB`-algebras.
* `Papers.arxiv_2510_23094.CongruenceDecompData`,
  `Papers.arxiv_2510_23094.FullCongruenceDecompData`,
  `Papers.arxiv_2510_23094.decompDataOfCon`,
  `Papers.arxiv_2510_23094.decompCon_decompDataOfCon`,
  `Papers.arxiv_2510_23094.example5_2_remark5_4_f_injective_not_surjective`,
  `Papers.arxiv_2510_23094.example5_4_literalRel_not_equivalence`,
  `Papers.arxiv_2510_23094.chiCon_QB6_iff_repaired_pairs`,
  `Papers.arxiv_2510_23094.remark5_5_bijective_f`: conditions `(C1)–(C3)`, synthesis and converse
  decomposition on `QB`-algebras, and concrete examples on $\mathbf{4}$, $\mathbf{F}_3$, and
  $\mathbf{6}$.

## Source correspondence

* Lemma 5.6, Proposition 5.1, Remark 5.1, Corollary 5.1:
  `nonFlatPairRel` through `eq_iSup_nonFlatPairCon_iff_of_exists_isIrregular`.
* Lemma 5.7, Proposition 5.2, Remark 5.2, Proposition 5.3: `flatPairRel` through
  `flatPairCon_eq_flatDecompCon`.
* Proposition 5.4, Lemma 5.8, Propositions 5.5–5.6, Remark 5.3, Examples 5.2–5.4, Remarks 5.4–5.5:
  `cloudUnion` through `remark5_5_bijective_f`.

## Formalization Notes

* **Corollary 5.1(1) (`arXiv:2510.23094v1`, Section 5, lines 667–670)**: Proposition 5.1 allows
  $x = y \in \mathscr{IR}(Q)$, giving $\theta_{a, a} = \bot$ on $\mathbf{4}$
  (`qb4_counterexample_cor5_1_part1_diag`), and for $x = a \neq e = y$ on $\mathbf{6}$,
  $\bot < (\Delta_{\mathscr{R}(\mathbf{6})})_{a, e} < \nabla_{a, e}$
  (`qb6_counterexample_cor5_1_part1`). Sharp repairs: `covBy_nonFlatPairCon_of_ne`,
  `isAtom_nonFlatPairCon_iff`.
* **Corollary 5.1(2) (`arXiv:2510.23094v1`, Section 5, lines 672–673)**: Joins of $\theta_{x, y}$
  lie below $\mathscr{R}(Q)^2 \cup \mathscr{IR}(Q)^2$, omitting $\chi$ and $\nabla$ on $\mathbf{4}$
  (`qb4_counterexample_cor5_1_part2`); sharp criterion in
  `eq_regularDiagExtCon_sup_iSup_nonFlatPairCon_iff`.
* **Remark 5.2 (`arXiv:2510.23094v1`, Section 5, lines 724–726)**: Counterexample on $\mathbf{F}_5$
  (`f5_counterexample_remark5_2`); sharp criterion in `flatPairCon_eq_qbConGen_iff`.
* **Example 5.4 (`arXiv:2510.23094v1`, Section 5, lines 911–914)**: Intransitivity of the 20-pair
  list (`example5_4_literalRel_not_equivalence`) and 18-pair repair $\chi^{\mathbf{6}}$
  (`chiCon_QB6_iff_repaired_pairs`, `remark5_5_bijective_f`).
-/

public section

namespace Papers.arxiv_2510_23094

/-! ### 1. Diagonal regular extension and non-flat pointwise extension $\theta_{x, y}$ -/

section NonFlatPointwise
variable {Q : Type*} [QuasiBooleanAlgebra Q]

/-- Projection sending `a : Q` to the regular element `a ⊔ a` in `RegularSubalgebra Q`. -/
@[expose] def toRegSup (a : Q) : RegularSubalgebra Q := ⟨a ⊔ a, isRegular_sup_self a⟩

@[simp, grind =] theorem coe_toRegSup (a : Q) : (toRegSup a : Q) = a ⊔ a := rfl
@[simp, grind =] theorem toRegSup_coe (rx : RegularSubalgebra Q) : toRegSup (rx : Q) = rx :=
  RegularSubalgebra.ext rx.property
/-- Join of `toRegSup a` and `toRegSup c` coerces to `a ⊔ c`. -/
@[grind =] theorem coe_toRegSup_sup (a c : Q) :
    ((toRegSup a ⊔ toRegSup c : RegularSubalgebra Q) : Q) = a ⊔ c := by
  change (a ⊔ a) ⊔ (c ⊔ c) = a ⊔ c; rw [sup_sup_idem_left, QuasiLattice.sup_sup_idem_right]
/-- Meet of `toRegSup a` and `toRegSup c` coerces to `a ⊓ c`. -/
@[grind =] theorem coe_toRegSup_inf (a c : Q) :
    ((toRegSup a ⊓ toRegSup c : RegularSubalgebra Q) : Q) = a ⊓ c := by
  change (a ⊔ a) ⊓ (c ⊔ c) = a ⊓ c; rw [sup_self_inf_left, inf_sup_self_right]
@[simp, grind =] theorem toRegSup_compl (a : Q) : (toRegSup a)ᶜ = toRegSup aᶜ :=
  RegularSubalgebra.ext (compl_sup_self_eq a)

/-- Binary relation $\theta \cup \Delta_Q$ extending `θ : QBCon (RegularSubalgebra Q)` by `=`. -/
@[expose] def regularDiagExtRel (θ : QBCon (RegularSubalgebra Q)) (a b : Q) : Prop :=
  (∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨ a = b

theorem regularDiagExtRel_def (θ : QBCon (RegularSubalgebra Q)) (a b : Q) :
    regularDiagExtRel θ a b =
      ((∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨ a = b) := rfl

private lemma toRegSup_con_of_regularDiagExtRel {θ : QBCon (RegularSubalgebra Q)} {a b : Q}
    (h : regularDiagExtRel θ a b) : θ (toRegSup a) (toRegSup b) := by
  rcases h with ⟨rx, ry, rfl, rfl, hθ⟩ | rfl
  · simpa only [toRegSup_coe] using hθ
  · exact θ.refl (toRegSup a)

/-- Diagonal congruence extension $\theta \cup \Delta_Q$ of `θ : QBCon (RegularSubalgebra Q)`. -/
@[expose] def regularDiagExtCon (θ : QBCon (RegularSubalgebra Q)) : QBCon Q where
  r := regularDiagExtRel θ
  iseqv := ⟨fun _ ↦ Or.inr rfl,
    fun | Or.inl ⟨rx, ry, hx, hy, h⟩ => Or.inl ⟨ry, rx, hy, hx, θ.symm h⟩
        | Or.inr h => Or.inr h.symm,
    fun h₁ h₂ ↦ match h₁, h₂ with
      | Or.inr h, h₂ => h.symm ▸ h₂ | h₁, Or.inr h => h ▸ h₁
      | Or.inl ⟨rx, ry, hx, hy, h₁⟩, Or.inl ⟨ry', rz, hy', hz, h₂⟩ =>
        Or.inl ⟨rx, rz, hx, hz, θ.trans h₁ (RegularSubalgebra.ext (hy'.trans hy.symm) ▸ h₂)⟩⟩
  sup' := by
    intro a b c d h₁ h₂
    exact Or.inl ⟨toRegSup a ⊔ toRegSup c, toRegSup b ⊔ toRegSup d, coe_toRegSup_sup a c,
      coe_toRegSup_sup b d,
      θ.sup (toRegSup_con_of_regularDiagExtRel h₁) (toRegSup_con_of_regularDiagExtRel h₂)⟩
  inf' := by
    intro a b c d h₁ h₂
    exact Or.inl ⟨toRegSup a ⊓ toRegSup c, toRegSup b ⊓ toRegSup d, coe_toRegSup_inf a c,
      coe_toRegSup_inf b d,
      θ.inf (toRegSup_con_of_regularDiagExtRel h₁) (toRegSup_con_of_regularDiagExtRel h₂)⟩
  compl' := fun | Or.inl ⟨rx, ry, hx, hy, h⟩ =>
                  Or.inl ⟨rxᶜ, ryᶜ, congrArg Compl.compl hx, congrArg Compl.compl hy, θ.compl h⟩
                | Or.inr h => Or.inr (congrArg Compl.compl h)

@[simp, grind =] theorem regularDiagExtCon_apply (θ : QBCon (RegularSubalgebra Q)) (a b : Q) :
    regularDiagExtCon θ a b ↔
      (∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨ a = b := Iff.rfl
@[simp] theorem comap_regularDiagExtCon (θ : QBCon (RegularSubalgebra Q)) :
    (regularDiagExtCon θ).comap (QBEmbedding.regularSubtype Q).toQBHom = θ := by
  ext rx ry; simp only [QBCon.comap_apply, QBEmbedding.coe_toQBHom,
    QBEmbedding.regularSubtype_apply, regularDiagExtCon_apply]
  exact ⟨fun | Or.inl ⟨_, _, hx, hy, h⟩ => RegularSubalgebra.ext hx ▸ RegularSubalgebra.ext hy ▸ h
             | Or.inr h => RegularSubalgebra.ext h ▸ θ.refl rx,
         fun h ↦ Or.inl ⟨rx, ry, rfl, rfl, h⟩⟩
@[simp] theorem regularDiagExtCon_bot :
    regularDiagExtCon (⊥ : QBCon (RegularSubalgebra Q)) = ⊥ := by
  ext a b; simp only [regularDiagExtCon_apply, QBCon.bot_apply]
  exact ⟨by rintro (⟨_, _, rfl, rfl, rfl⟩ | rfl) <;> rfl, Or.inr⟩
@[simp] theorem regularDiagExtCon_top :
    regularDiagExtCon (⊤ : QBCon (RegularSubalgebra Q)) = tauCon Q := by
  ext a b; simp only [regularDiagExtCon_apply, QBCon.top_apply, and_true, tauCon_iff]
  exact ⟨fun | Or.inl ⟨rx, ry, hx, hy⟩ => Or.inr ⟨hx ▸ rx.property, hy ▸ ry.property⟩
             | Or.inr h => Or.inl h,
         fun | Or.inl h => Or.inr h | Or.inr ⟨ha, hb⟩ => Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl, rfl⟩⟩
@[simp] theorem regularDiagExtCon_le_iff {θ₁ θ₂ : QBCon (RegularSubalgebra Q)} :
    regularDiagExtCon θ₁ ≤ regularDiagExtCon θ₂ ↔ θ₁ ≤ θ₂ :=
  ⟨fun h rx ry hθ ↦ (QBCon.ext_iff.mp (comap_regularDiagExtCon θ₂) rx ry).mp
      (h (Or.inl ⟨rx, ry, rfl, rfl, hθ⟩)),
   fun h _ _ ↦ fun | Or.inl ⟨rx, ry, hx, hy, hθ⟩ => Or.inl ⟨rx, ry, hx, hy, h hθ⟩
                   | Or.inr h' => Or.inr h'⟩

theorem eq_regularDiagExtCon_of_le {θ : QBCon (RegularSubalgebra Q)} {c : QBCon Q}
    (hc : c ≤ regularDiagExtCon θ) :
    c = regularDiagExtCon (c.comap (QBEmbedding.regularSubtype Q).toQBHom) := by
  ext a b; simp only [regularDiagExtCon_apply, QBCon.comap_apply, QBEmbedding.coe_toQBHom,
    QBEmbedding.regularSubtype_apply]
  exact ⟨fun hab ↦ match hc hab with
      | Or.inl ⟨rx, ry, hx, hy, _⟩ => Or.inl ⟨rx, ry, hx, hy, hx.symm ▸ hy.symm ▸ hab⟩
      | Or.inr h => Or.inr h,
    fun | Or.inl ⟨_, _, hx, hy, hab⟩ => hx ▸ hy ▸ hab | Or.inr h => h ▸ c.refl a⟩

theorem isAtom_regularDiagExtCon_iff {θ : QBCon (RegularSubalgebra Q)} :
    IsAtom (regularDiagExtCon θ) ↔ IsAtom θ := by
  refine ⟨fun h ↦ ⟨?_, fun θ' hθ' ↦ ?_⟩, fun h ↦ ⟨?_, fun c hc ↦ ?_⟩⟩
  · rintro rfl; exact h.1 regularDiagExtCon_bot
  · have hbot := h.2 _ (lt_of_le_not_ge (regularDiagExtCon_le_iff.mpr hθ'.le)
      (regularDiagExtCon_le_iff.not.mpr hθ'.not_ge))
    rw [← regularDiagExtCon_bot] at hbot
    exact le_antisymm (regularDiagExtCon_le_iff.mp hbot.le) bot_le
  · intro hbot; rw [← regularDiagExtCon_bot] at hbot
    exact h.1 (le_antisymm (regularDiagExtCon_le_iff.mp hbot.le) bot_le)
  · let θ' := c.comap (QBEmbedding.regularSubtype Q).toQBHom
    have hc_eq : c = regularDiagExtCon θ' := eq_regularDiagExtCon_of_le hc.le
    have hlt : θ' < θ := lt_of_le_not_ge (regularDiagExtCon_le_iff.mp (hc_eq ▸ hc.le))
      (regularDiagExtCon_le_iff.not.mp (hc_eq ▸ hc.not_ge))
    rw [hc_eq, h.2 θ' hlt, regularDiagExtCon_bot]

/-- Binary relation $\theta_{x, y} = \theta \cup \Delta \cup \{\langle x, y \rangle,
\langle y, x \rangle, \langle x^\ast, y^\ast \rangle, \langle y^\ast, x^\ast \rangle\}$. -/
@[expose] def nonFlatPairRel (θ : QBCon (RegularSubalgebra Q)) (x y a b : Q) : Prop :=
  (∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨
    a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨ (a = yᶜ ∧ b = xᶜ)

theorem nonFlatPairRel_def (θ : QBCon (RegularSubalgebra Q)) (x y a b : Q) :
    nonFlatPairRel θ x y a b =
      ((∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨
        a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨ (a = yᶜ ∧ b = xᶜ)) := rfl

theorem nonFlatPairRel_iff_blocks (θ : QBCon (RegularSubalgebra Q)) (x y a b : Q) :
    nonFlatPairRel θ x y a b ↔
      (∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨
        a = b ∨ (a ∈ ({x, y} : Set Q) ∧ b ∈ ({x, y} : Set Q)) ∨
        (a ∈ ({xᶜ, yᶜ} : Set Q) ∧ b ∈ ({xᶜ, yᶜ} : Set Q)) := by
  simp only [nonFlatPairRel_def, Set.mem_insert_iff, Set.mem_singleton_iff]; grind

/-- On a non-flat `QB`-algebra `Q`, `nonFlatPairRel θ x y` is an equivalence relation. -/
theorem equivalence_nonFlatPairRel (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) {x y : Q}
    (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    Equivalence (nonFlatPairRel θ x y) := by
  have hy_irreg : IsIrregular y := by rw [isIrregular_iff, ← mem_regularSet_iff]; exact hy.2
  have hy_cloud : y ∈ cloud x :=
    mem_cloud_iff.mpr (by have h := mem_cloud_iff.mp hy.1; rwa [sup_idem_of_sup] at h)
  have hnot_xy {u : Q} (hu : u ∈ ({x, y} : Set Q)) (hr : IsRegular u) : False := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    exact hu.elim (fun h ↦ hx (h ▸ hr)) (fun h ↦ hy_irreg (h ▸ hr))
  have hnot_xcyc {u : Q} (hu : u ∈ ({xᶜ, yᶜ} : Set Q)) (hr : IsRegular u) : False := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    exact hu.elim (fun h ↦ hx.compl (h ▸ hr)) (fun h ↦ hy_irreg.compl (h ▸ hr))
  have hdisj {u : Q} (hu₁ : u ∈ ({x, y} : Set Q)) (hu₂ : u ∈ ({xᶜ, yᶜ} : Set Q)) : False := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hu₂
    have h₁ : u ∈ cloud x := by
      rcases hu₁ with rfl | rfl
      · exact self_mem_cloud u
      · exact hy_cloud
    have h₂ : u ∈ cloud xᶜ := by
      rcases hu₂ with rfl | rfl
      · exact compl_mem_cloud_compl (self_mem_cloud x)
      · exact compl_mem_cloud_compl hy_cloud
    exact Set.disjoint_left.mp (disjoint_cloud_cloud_compl hQ x) h₁ h₂
  refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun hab ↦ ?_, fun hab hbc ↦ ?_⟩
  · rw [nonFlatPairRel_iff_blocks] at hab ⊢
    exact hab.imp (fun ⟨rx, ry, hx, hy, h⟩ ↦ ⟨ry, rx, hy, hx, θ.symm h⟩)
      (fun h ↦ h.imp Eq.symm fun h' ↦ h'.imp And.symm And.symm)
  · rw [nonFlatPairRel_iff_blocks] at hab hbc ⊢
    match hab, hbc with
    | Or.inr (Or.inl h), hbc => exact h.symm ▸ hbc
    | hab, Or.inr (Or.inl h) => exact h ▸ hab
    | Or.inl ⟨rx, ry, hx, hy, h₁⟩, Or.inl ⟨ry', rz, hy', hz, h₂⟩ =>
      exact Or.inl ⟨rx, rz, hx, hz, θ.trans h₁ (RegularSubalgebra.ext (hy'.trans hy.symm) ▸ h₂)⟩
    | Or.inl ⟨_, ry, _, hy, _⟩, Or.inr (Or.inr (Or.inl ⟨hb', _⟩)) =>
      exact False.elim (hnot_xy hb' (hy ▸ ry.property))
    | Or.inl ⟨_, ry, _, hy, _⟩, Or.inr (Or.inr (Or.inr ⟨hb', _⟩)) =>
      exact False.elim (hnot_xcyc hb' (hy ▸ ry.property))
    | Or.inr (Or.inr (Or.inl ⟨_, hb⟩)), Or.inl ⟨ry', _, hy', _, _⟩ =>
      exact False.elim (hnot_xy hb (hy' ▸ ry'.property))
    | Or.inr (Or.inr (Or.inr ⟨_, hb⟩)), Or.inl ⟨ry', _, hy', _, _⟩ =>
      exact False.elim (hnot_xcyc hb (hy' ▸ ry'.property))
    | Or.inr (Or.inr (Or.inl ⟨ha, _⟩)), Or.inr (Or.inr (Or.inl ⟨_, hc⟩)) =>
      exact Or.inr (Or.inr (Or.inl ⟨ha, hc⟩))
    | Or.inr (Or.inr (Or.inl ⟨_, hb⟩)), Or.inr (Or.inr (Or.inr ⟨hb', _⟩)) =>
      exact False.elim (hdisj hb hb')
    | Or.inr (Or.inr (Or.inr ⟨_, hb⟩)), Or.inr (Or.inr (Or.inl ⟨hb', _⟩)) =>
      exact False.elim (hdisj hb' hb)
    | Or.inr (Or.inr (Or.inr ⟨ha, _⟩)), Or.inr (Or.inr (Or.inr ⟨_, hc⟩)) =>
      exact Or.inr (Or.inr (Or.inr ⟨ha, hc⟩))

private lemma toRegSup_con_of_nonFlatPairRel {θ : QBCon (RegularSubalgebra Q)} {x y a b : Q}
    (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) (hab : nonFlatPairRel θ x y a b) :
    θ (toRegSup a) (toRegSup b) := by
  have heq_xy : toRegSup x = toRegSup y :=
    RegularSubalgebra.ext (by have h := mem_cloud_iff.mp hy.1; rwa [sup_idem_of_sup] at h)
  have heq_xcyc : toRegSup xᶜ = toRegSup yᶜ := by
    rw [← toRegSup_compl, ← toRegSup_compl, heq_xy]
  rcases hab with ⟨rx, ry, rfl, rfl, h⟩ | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [toRegSup_coe] using h
  · exact θ.refl (toRegSup a)
  · rw [heq_xy]
  · rw [heq_xy]
  · rw [heq_xcyc]
  · rw [heq_xcyc]

/-- Pointwise congruence extension $\theta_{x, y}$ on a non-flat quasi-Boolean algebra `Q`. -/
@[expose] def nonFlatPairCon (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) {x y : Q}
    (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) : QBCon Q where
  r := nonFlatPairRel θ x y
  iseqv := equivalence_nonFlatPairRel hQ θ hx hy
  sup' h₁ h₂ := by exact Or.inl ⟨toRegSup _ ⊔ toRegSup _, toRegSup _ ⊔ toRegSup _,
    coe_toRegSup_sup _ _, coe_toRegSup_sup _ _,
    θ.sup (toRegSup_con_of_nonFlatPairRel hy h₁) (toRegSup_con_of_nonFlatPairRel hy h₂)⟩
  inf' h₁ h₂ := by exact Or.inl ⟨toRegSup _ ⊓ toRegSup _, toRegSup _ ⊓ toRegSup _,
    coe_toRegSup_inf _ _, coe_toRegSup_inf _ _,
    θ.inf (toRegSup_con_of_nonFlatPairRel hy h₁) (toRegSup_con_of_nonFlatPairRel hy h₂)⟩
  compl' hab := by
    rw [nonFlatPairRel_iff_blocks] at hab ⊢
    rcases hab with ⟨rx, ry, rfl, rfl, h⟩ | rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨rxᶜ, ryᶜ, rfl, rfl, θ.compl h⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr
        ⟨by rcases ha with rfl | rfl <;> simp, by rcases hb with rfl | rfl <;> simp⟩))
    · exact Or.inr (Or.inr (Or.inl
        ⟨by rcases ha with rfl | rfl <;> simp, by rcases hb with rfl | rfl <;> simp⟩))

@[simp, grind =] theorem nonFlatPairCon_apply (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q))
    {x y : Q} (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) (a b : Q) :
    nonFlatPairCon hQ θ hx hy a b ↔ nonFlatPairRel θ x y a b := Iff.rfl
/-- Restricting `nonFlatPairCon hQ θ hx hy` to regular elements recovers `θ`. -/
theorem nonFlatPairCon_restrict_regular (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q))
    {x y : Q} (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q)
    (rx ry : RegularSubalgebra Q) : nonFlatPairCon hQ θ hx hy rx.val ry.val ↔ θ rx ry := by
  have hy_irreg : IsIrregular y := by rw [isIrregular_iff, ← mem_regularSet_iff]; exact hy.2
  simp only [nonFlatPairCon_apply, nonFlatPairRel_def]
  refine ⟨?_, fun h ↦ Or.inl ⟨rx, ry, rfl, rfl, h⟩⟩
  rintro (⟨_, _, h₁, h₂, h⟩ | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact RegularSubalgebra.ext h₁ ▸ RegularSubalgebra.ext h₂ ▸ h
  · exact RegularSubalgebra.ext h ▸ θ.refl rx
  · exact False.elim (hx (h ▸ rx.property))
  · exact False.elim (hy_irreg (h ▸ rx.property))
  · exact False.elim (hx.compl (h ▸ rx.property))
  · exact False.elim (hy_irreg.compl (h ▸ rx.property))
@[simp] theorem comap_nonFlatPairCon (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) {x y : Q}
    (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    (nonFlatPairCon hQ θ hx hy).comap (QBEmbedding.regularSubtype Q).toQBHom = θ :=
  QBCon.ext (nonFlatPairCon_restrict_regular hQ θ hx hy)
theorem regularDiagExtCon_le_nonFlatPairCon (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q))
    {x y : Q} (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    regularDiagExtCon θ ≤ nonFlatPairCon hQ θ hx hy :=
  fun _ _ ↦ fun | Or.inl hreg => Or.inl hreg | Or.inr h => Or.inr (Or.inl h)
theorem nonFlatPairCon_eq_regularDiagExtCon_of_eq (hQ : ¬ IsFlat Q)
    (θ : QBCon (RegularSubalgebra Q)) {x y : Q} (hx : IsIrregular x)
    (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) (hxy : x = y) :
    nonFlatPairCon hQ θ hx hy = regularDiagExtCon θ := by
  refine le_antisymm (fun a b hab ↦ ?_) (regularDiagExtCon_le_nonFlatPairCon hQ θ hx hy)
  simp only [nonFlatPairCon_apply, nonFlatPairRel_def, regularDiagExtCon_apply] at hab ⊢; grind

/-- `nonFlatPairCon hQ θ hx hy` is the least congruence containing `θ` on `RegularSubalgebra Q` and
`(x, y)`. -/
theorem nonFlatPairCon_eq_qbConGen (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) {x y : Q}
    (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    nonFlatPairCon hQ θ hx hy = qbConGen (fun a b ↦
      (∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨ (a = x ∧ b = y)) := by
  let g := qbConGen (fun a b : Q ↦
    (∃ rx ry : RegularSubalgebra Q, rx.val = a ∧ ry.val = b ∧ θ rx ry) ∨ (a = x ∧ b = y))
  have hxy_g : g x y := le_qbConGen (Or.inr ⟨rfl, rfl⟩)
  refine le_antisymm ?_ (qbConGen_le fun _ _ ↦ fun
    | Or.inl hreg => Or.inl hreg | Or.inr h => Or.inr (Or.inr (Or.inl h)))
  rintro a b (hreg | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact le_qbConGen (Or.inl hreg)
  · exact g.refl a
  · exact hxy_g
  · exact g.symm hxy_g
  · exact g.compl hxy_g
  · exact g.symm (g.compl hxy_g)

/-! ### 2. Atomicity and congruence generation: counterexamples and sharp repairs -/

/-- Whenever `x ≠ y`, `nonFlatPairCon hQ θ hx hy` strictly covers `regularDiagExtCon θ`. -/
theorem covBy_nonFlatPairCon_of_ne (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) {x y : Q}
    (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) (hxy : x ≠ y) :
    regularDiagExtCon θ ⋖ nonFlatPairCon hQ θ hx hy := by
  have hnot_diag : ¬ regularDiagExtCon θ x y :=
    fun | Or.inl ⟨rx, _, hrx, _, _⟩ => hx (hrx ▸ rx.property) | Or.inr heq => hxy heq
  refine ⟨lt_of_le_not_ge (regularDiagExtCon_le_nonFlatPairCon hQ θ hx hy) fun h ↦
    hnot_diag (h (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), fun c hac hcb ↦ ?_⟩
  by_cases hcxy : c x y
  · apply hcb.not_ge; rw [nonFlatPairCon_eq_qbConGen hQ θ hx hy]
    exact qbConGen_le fun _ _ ↦ fun
      | Or.inl hreg => hac.le (Or.inl hreg) | Or.inr ⟨ha, hb⟩ => ha ▸ hb ▸ hcxy
  · apply hac.not_ge; intro a b hab
    rcases hcb.le hab with hreg | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hreg
    · exact Or.inr rfl
    · exact False.elim (hcxy hab)
    · exact False.elim (hcxy (c.symm hab))
    · exact False.elim (hcxy (c.compl_iff.mp hab))
    · exact False.elim (hcxy (c.symm (c.compl_iff.mp hab)))

/-- For `x ≠ y`, `nonFlatPairCon hQ θ hx hy` is an atom of `QBCon Q` iff `θ = ⊥`. -/
theorem isAtom_nonFlatPairCon_iff_of_ne (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q))
    {x y : Q} (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) (hxy : x ≠ y) :
    IsAtom (nonFlatPairCon hQ θ hx hy) ↔ θ = ⊥ := by
  have hcov := covBy_nonFlatPairCon_of_ne hQ θ hx hy hxy
  refine ⟨fun hatom ↦ ?_, fun hbot ↦ ?_⟩
  · have hdiag_bot : regularDiagExtCon θ = ⊥ := hatom.2 _ hcov.lt
    rw [← regularDiagExtCon_bot] at hdiag_bot
    exact le_antisymm (regularDiagExtCon_le_iff.mp hdiag_bot.le) bot_le
  · subst hbot; rwa [← bot_covBy_iff, ← regularDiagExtCon_bot]

/-- Complete atomicity criterion for `nonFlatPairCon hQ θ hx hy` in `QBCon Q`. -/
theorem isAtom_nonFlatPairCon_iff (hQ : ¬ IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) {x y : Q}
    (hx : IsIrregular x) (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    IsAtom (nonFlatPairCon hQ θ hx hy) ↔ (θ = ⊥ ∧ x ≠ y) ∨ (IsAtom θ ∧ x = y) := by
  by_cases hxy : x = y
  · rw [nonFlatPairCon_eq_regularDiagExtCon_of_eq hQ θ hx hy hxy, isAtom_regularDiagExtCon_iff]
    simp [hxy]
  · rw [isAtom_nonFlatPairCon_iff_of_ne hQ θ hx hy hxy]; simp [hxy]

end NonFlatPointwise

theorem qb4_isIrregular_a : IsIrregular QB4.a := by rw [isIrregular_iff, isRegular_iff]; decide
theorem qb4_isIrregular_b : IsIrregular QB4.b := by rw [isIrregular_iff, isRegular_iff]; decide
theorem qb4_a_mem_cloud_diff_regular : QB4.a ∈ cloud (QB4.a ⊔ QB4.a) \ regularSet QB4 :=
  ⟨by rw [mem_cloud_iff]; decide, by rw [mem_regularSet_iff, isRegular_iff]; decide⟩
/-- Diagonal counterexample on `QB4`: for `θ = ⊥` and `x = y = .a`, `nonFlatPairCon` equals `⊥`. -/
theorem qb4_counterexample_cor5_1_part1_diag :
    let c := nonFlatPairCon QB4.not_isFlat ⊥ qb4_isIrregular_a qb4_a_mem_cloud_diff_regular
    c = ⊥ ∧ ¬ IsAtom c := by
  dsimp only
  have hbot : nonFlatPairCon QB4.not_isFlat ⊥ qb4_isIrregular_a qb4_a_mem_cloud_diff_regular = ⊥ :=
    (nonFlatPairCon_eq_regularDiagExtCon_of_eq _ _ _ _ rfl).trans regularDiagExtCon_bot
  exact ⟨hbot, fun hatom ↦ hatom.1 hbot⟩
theorem qb6_isIrregular_a : IsIrregular QB6.a := by rw [isIrregular_iff, isRegular_iff]; decide
theorem qb6_isIrregular_f : IsIrregular QB6.f := by rw [isIrregular_iff, isRegular_iff]; decide
theorem qb6_e_mem_cloud_a_diff_regular : QB6.e ∈ cloud (QB6.a ⊔ QB6.a) \ regularSet QB6 :=
  ⟨by rw [mem_cloud_iff]; decide, by rw [mem_regularSet_iff, isRegular_iff]; decide⟩
/-- Distinct-element counterexample on `QB6` for atomicity of `nonFlatPairCon` at `θ = ⊤`. -/
theorem qb6_counterexample_cor5_1_part1 :
    let c₀ := nonFlatPairCon QB6.not_isFlat ⊥ qb6_isIrregular_a qb6_e_mem_cloud_a_diff_regular
    let c₁ := nonFlatPairCon QB6.not_isFlat ⊤ qb6_isIrregular_a qb6_e_mem_cloud_a_diff_regular
    QB6.a ≠ QB6.e ∧ ⊥ < c₀ ∧ c₀ < c₁ ∧ ¬ IsAtom c₁ := by
  dsimp only; have hne : QB6.a ≠ QB6.e := by decide
  have h01_ne : (⊥ : RegularSubalgebra QB6) ≠ ⊤ := fun h ↦ by
    have hv : QB6.zero = QB6.one := congrArg RegularSubalgebra.val h; revert hv; decide
  have htop_ne_bot : (⊤ : QBCon (RegularSubalgebra QB6)) ≠ ⊥ :=
    fun h ↦ h01_ne ((QBCon.ext_iff.mp h ⊥ ⊤).mp trivial)
  have hatom₀ := (isAtom_nonFlatPairCon_iff_of_ne QB6.not_isFlat ⊥ qb6_isIrregular_a
    qb6_e_mem_cloud_a_diff_regular hne).mpr rfl
  have hle₀₁ : nonFlatPairCon QB6.not_isFlat ⊥ qb6_isIrregular_a qb6_e_mem_cloud_a_diff_regular ≤
      nonFlatPairCon QB6.not_isFlat ⊤ qb6_isIrregular_a qb6_e_mem_cloud_a_diff_regular :=
    fun _ _ ↦ fun | Or.inl ⟨rx, ry, hx, hy, _⟩ => Or.inl ⟨rx, ry, hx, hy, trivial⟩
                  | Or.inr hrest => Or.inr hrest
  refine ⟨hne, hatom₀.bot_lt, lt_of_le_not_ge hle₀₁ fun hge ↦ h01_ne ?_,
    fun h ↦ htop_ne_bot ((isAtom_nonFlatPairCon_iff_of_ne _ _ _ _ hne).mp h)⟩
  exact (nonFlatPairCon_restrict_regular _ _ _ _ ⊥ ⊤).mp (hge (Or.inl ⟨⊥, ⊤, rfl, rfl, trivial⟩))

/-- Block congruence $\mathscr{R}(Q)^2 \cup \mathscr{IR}(Q)^2$ separating regular and irregular
elements. -/
@[expose] def splitRegIrregCon (Q : Type*) [QuasiBooleanAlgebra Q] : QBCon Q where
  r a b := (IsRegular a ∧ IsRegular b) ∨ (IsIrregular a ∧ IsIrregular b)
  iseqv := ⟨fun a ↦ (Classical.em (IsRegular a)).elim (fun ha ↦ Or.inl ⟨ha, ha⟩)
      (fun ha ↦ Or.inr ⟨ha, ha⟩),
    fun | Or.inl ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩ | Or.inr ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩,
    fun h₁ h₂ ↦ match h₁, h₂ with
      | Or.inl ⟨ha, _⟩, Or.inl ⟨_, hc⟩ => Or.inl ⟨ha, hc⟩
      | Or.inl ⟨_, hb⟩, Or.inr ⟨hb', _⟩ => False.elim (hb' hb)
      | Or.inr ⟨_, hb⟩, Or.inl ⟨hb', _⟩ => False.elim (hb hb')
      | Or.inr ⟨ha, _⟩, Or.inr ⟨_, hc⟩ => Or.inr ⟨ha, hc⟩⟩
  sup' _ _ := Or.inl ⟨isRegular_sup _ _, isRegular_sup _ _⟩
  inf' _ _ := Or.inl ⟨isRegular_inf _ _, isRegular_inf _ _⟩
  compl' := fun | Or.inl ⟨ha, hb⟩ => Or.inl ⟨ha.compl, hb.compl⟩
                | Or.inr ⟨ha, hb⟩ => Or.inr ⟨ha.compl, hb.compl⟩
@[simp, grind =] theorem splitRegIrregCon_apply {Q : Type*} [QuasiBooleanAlgebra Q] (a b : Q) :
    splitRegIrregCon Q a b ↔ (IsRegular a ∧ IsRegular b) ∨ (IsIrregular a ∧ IsIrregular b) :=
  Iff.rfl

/-- Congruence $\mathscr{R}(Q)^2 \cup (\chi \cap \mathscr{IR}(Q)^2)$ bounding joins of
`regularDiagExtCon` and `nonFlatPairCon`. -/
@[expose] def splitRegChiIrregCon (Q : Type*) [QuasiBooleanAlgebra Q] : QBCon Q where
  r a b := (IsRegular a ∧ IsRegular b) ∨ (IsIrregular a ∧ IsIrregular b ∧ chiCon Q a b)
  iseqv := ⟨fun a ↦ (Classical.em (IsRegular a)).elim (fun ha ↦ Or.inl ⟨ha, ha⟩)
      (fun ha ↦ Or.inr ⟨ha, ha, (chiCon Q).refl a⟩),
    fun | Or.inl ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩
        | Or.inr ⟨ha, hb, hchi⟩ => Or.inr ⟨hb, ha, (chiCon Q).symm hchi⟩,
    fun h₁ h₂ ↦ match h₁, h₂ with
      | Or.inl ⟨ha, _⟩, Or.inl ⟨_, hc⟩ => Or.inl ⟨ha, hc⟩
      | Or.inl ⟨_, hb⟩, Or.inr ⟨hb', _, _⟩ => False.elim (hb' hb)
      | Or.inr ⟨_, hb, _⟩, Or.inl ⟨hb', _⟩ => False.elim (hb hb')
      | Or.inr ⟨ha, _, h₁⟩, Or.inr ⟨_, hc, h₂⟩ => Or.inr ⟨ha, hc, (chiCon Q).trans h₁ h₂⟩⟩
  sup' _ _ := Or.inl ⟨isRegular_sup _ _, isRegular_sup _ _⟩
  inf' _ _ := Or.inl ⟨isRegular_inf _ _, isRegular_inf _ _⟩
  compl' := fun | Or.inl ⟨ha, hb⟩ => Or.inl ⟨ha.compl, hb.compl⟩
                | Or.inr ⟨ha, hb, hchi⟩ => Or.inr ⟨ha.compl, hb.compl, (chiCon Q).compl hchi⟩

@[simp, grind =] theorem splitRegChiIrregCon_apply {Q : Type*} [QuasiBooleanAlgebra Q] (a b : Q) :
    splitRegChiIrregCon Q a b ↔
      (IsRegular a ∧ IsRegular b) ∨ (IsIrregular a ∧ IsIrregular b ∧ chiCon Q a b) := Iff.rfl

theorem splitRegChiIrregCon_le_splitRegIrregCon {Q : Type*} [QuasiBooleanAlgebra Q] :
    splitRegChiIrregCon Q ≤ splitRegIrregCon Q :=
  fun _ _ h ↦ h.imp id fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩

theorem nonFlatPairCon_le_splitRegChiIrregCon {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : ¬ IsFlat Q)
    (θ : QBCon (RegularSubalgebra Q)) {x y : Q} (hx : IsIrregular x)
    (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    nonFlatPairCon hQ θ hx hy ≤ splitRegChiIrregCon Q := by
  have hy_irreg : IsIrregular y := by rw [isIrregular_iff, ← mem_regularSet_iff]; exact hy.2
  have hchi : chiCon Q x y := by
    rw [chiCon_iff_sup_self]; have h := mem_cloud_iff.mp hy.1; rwa [sup_idem_of_sup] at h
  rw [nonFlatPairCon_eq_qbConGen]
  exact qbConGen_le fun _ _ ↦ fun
    | Or.inl ⟨rx, ry, hx', hy', _⟩ => Or.inl ⟨hx' ▸ rx.property, hy' ▸ ry.property⟩
    | Or.inr ⟨ha, hb⟩ => ha ▸ hb ▸ Or.inr ⟨hx, hy_irreg, hchi⟩

theorem nonFlatPairCon_le_splitRegIrregCon {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : ¬ IsFlat Q)
    (θ : QBCon (RegularSubalgebra Q)) {x y : Q} (hx : IsIrregular x)
    (hy : y ∈ cloud (x ⊔ x) \ regularSet Q) :
    nonFlatPairCon hQ θ hx hy ≤ splitRegIrregCon Q :=
  (nonFlatPairCon_le_splitRegChiIrregCon hQ θ hx hy).trans splitRegChiIrregCon_le_splitRegIrregCon

theorem qbConGen_mem_eq_sSup {Q : Type*} [QuasiBooleanAlgebra Q] (S : Set (QBCon Q)) :
    qbConGen (fun a b ↦ ∃ c ∈ S, c a b) = sSup S :=
  le_antisymm (qbConGen_le fun _ _ ⟨_, hcS, hab⟩ ↦ le_sSup hcS hab)
    (sSup_le fun c hcS _ _ hab ↦ le_qbConGen ⟨c, hcS, hab⟩)

/-- Counterexample on `QB4`: for any family `S` of congruences of the form `nonFlatPairCon`,
`sSup S ≤ splitRegIrregCon QB4`, so neither `chiCon QB4` nor `⊤` equals `sSup S`. -/
theorem qb4_counterexample_cor5_1_part2 (S : Set (QBCon QB4))
    (hS : ∀ c ∈ S, ∃ (θ : QBCon (RegularSubalgebra QB4)) (x y : QB4) (hx : IsIrregular x)
      (hy : y ∈ cloud (x ⊔ x) \ regularSet QB4),
      c = nonFlatPairCon QB4.not_isFlat θ hx hy) :
    sSup S ≤ splitRegIrregCon QB4 ∧ ¬ (chiCon QB4 ≤ splitRegIrregCon QB4) ∧
      sSup S ≠ chiCon QB4 ∧ sSup S ≠ ⊤ := by
  have hsSup : sSup S ≤ splitRegIrregCon QB4 := sSup_le fun c hcS ↦ by
    rcases hS c hcS with ⟨θ, x, y, hx, hy, rfl⟩
    exact nonFlatPairCon_le_splitRegIrregCon QB4.not_isFlat θ hx hy
  have hchi_zero_a : chiCon QB4 .zero .a := by rw [chiCon_iff_sup_self]; decide
  have hnot_split : ¬ splitRegIrregCon QB4 .zero .a := by
    rw [splitRegIrregCon_apply]; rintro (⟨_, ha_reg⟩ | ⟨h0_irreg, _⟩)
    · exact qb4_isIrregular_a ha_reg
    · exact h0_irreg isRegular_bot
  have hnot_chi_le : ¬ (chiCon QB4 ≤ splitRegIrregCon QB4) := fun h ↦ hnot_split (h hchi_zero_a)
  refine ⟨hsSup, hnot_chi_le, fun heq ↦ hnot_chi_le (heq ▸ hsSup), fun heq ↦ ?_⟩
  exact hnot_split ((heq ▸ hsSup : (⊤ : QBCon QB4) ≤ splitRegIrregCon QB4) trivial)

/-- Sharp characterization of congruences generated by `regularDiagExtCon` and `nonFlatPairCon`. -/
theorem eq_regularDiagExtCon_sup_iSup_nonFlatPairCon_iff {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : ¬ IsFlat Q) (ρ : QBCon Q) :
    let θ := ρ.comap (QBEmbedding.regularSubtype Q).toQBHom
    (ρ = regularDiagExtCon θ ⊔
      ⨆ (p : {p : Q × Q // IsIrregular p.1 ∧ p.2 ∈ cloud (p.1 ⊔ p.1) \ regularSet Q ∧ ρ p.1 p.2}),
        nonFlatPairCon hQ θ p.2.1 p.2.2.1) ↔
      (∀ a b : Q, ρ a b →
        (IsRegular a ∧ IsRegular b) ∨ (IsIrregular a ∧ IsIrregular b ∧ chiCon Q a b)) := by
  dsimp only
  let θ := ρ.comap (QBEmbedding.regularSubtype Q).toQBHom
  let Idx := {p : Q × Q // IsIrregular p.1 ∧ p.2 ∈ cloud (p.1 ⊔ p.1) \ regularSet Q ∧ ρ p.1 p.2}
  have hgen_le_bound :
      regularDiagExtCon θ ⊔ (⨆ p : Idx, nonFlatPairCon hQ θ p.2.1 p.2.2.1) ≤
        splitRegChiIrregCon Q :=
    sup_le (fun a _ ↦ fun
        | Or.inl ⟨rx, ry, hx, hy, _⟩ => Or.inl ⟨hx ▸ rx.property, hy ▸ ry.property⟩
        | Or.inr h => h ▸ (splitRegChiIrregCon Q).refl a)
      (iSup_le fun p ↦ nonFlatPairCon_le_splitRegChiIrregCon hQ θ p.2.1 p.2.2.1)
  refine ⟨fun heq a b hab ↦ hgen_le_bound (heq ▸ hab), fun hρ ↦ le_antisymm ?_ ?_⟩
  · intro a b hab
    rcases hρ a b hab with ⟨ha, hb⟩ | ⟨ha, hb, hchi⟩
    · exact le_sup_left (α := QBCon Q) (Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl, rfl, hab⟩)
    · have hb_mem : b ∈ cloud (a ⊔ a) \ regularSet Q :=
        ⟨by rw [mem_cloud_iff, sup_idem_of_sup]; exact chiCon_iff_sup_self.mp hchi,
         by rwa [mem_regularSet_iff, ← isIrregular_iff]⟩
      let p : Idx := ⟨(a, b), ha, hb_mem, hab⟩
      exact le_sup_right (α := QBCon Q)
        (le_iSup (fun q : Idx ↦ nonFlatPairCon hQ θ q.2.1 q.2.2.1) p
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · refine sup_le
      (fun a _ ↦ fun | Or.inl ⟨_, _, hx, hy, h⟩ => hx ▸ hy ▸ h | Or.inr h => h ▸ ρ.refl a)
      (iSup_le fun p ↦ ?_)
    rw [nonFlatPairCon_eq_qbConGen]
    exact qbConGen_le fun _ _ ↦ fun
      | Or.inl ⟨_, _, hx, hy, h⟩ => hx ▸ hy ▸ h | Or.inr ⟨ha, hb⟩ => ha ▸ hb ▸ p.2.2.2

theorem eq_iSup_nonFlatPairCon_iff_of_exists_isIrregular {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : ¬ IsFlat Q) (hIrreg : ∃ x : Q, IsIrregular x) (ρ : QBCon Q) :
    let θ := ρ.comap (QBEmbedding.regularSubtype Q).toQBHom
    (ρ = ⨆ (p : {p : Q × Q //
          IsIrregular p.1 ∧ p.2 ∈ cloud (p.1 ⊔ p.1) \ regularSet Q ∧ ρ p.1 p.2}),
        nonFlatPairCon hQ θ p.2.1 p.2.2.1) ↔
      (∀ a b : Q, ρ a b →
        (IsRegular a ∧ IsRegular b) ∨ (IsIrregular a ∧ IsIrregular b ∧ chiCon Q a b)) := by
  dsimp only; rcases hIrreg with ⟨x₀, hx₀⟩
  let θ := ρ.comap (QBEmbedding.regularSubtype Q).toQBHom
  let Idx := {p : Q × Q // IsIrregular p.1 ∧ p.2 ∈ cloud (p.1 ⊔ p.1) \ regularSet Q ∧ ρ p.1 p.2}
  let p₀ : Idx := ⟨(x₀, x₀), hx₀,
    ⟨by rw [mem_cloud_iff, sup_idem_of_sup], by rwa [mem_regularSet_iff, ← isIrregular_iff]⟩,
    ρ.refl x₀⟩
  have habsorb : regularDiagExtCon θ ≤ ⨆ p : Idx, nonFlatPairCon hQ θ p.2.1 p.2.2.1 :=
    (regularDiagExtCon_le_nonFlatPairCon hQ θ p₀.2.1 p₀.2.2.1).trans
      (le_iSup (fun p : Idx ↦ nonFlatPairCon hQ θ p.2.1 p.2.2.1) p₀)
  rw [← sup_eq_right.mpr habsorb]
  exact eq_regularDiagExtCon_sup_iSup_nonFlatPairCon_iff hQ ρ

/-! ### 3. Flat pointwise extension $\theta_{x, y}$ and least-congruence criterion -/

section FlatPointwise
variable {Q : Type*} [QuasiBooleanAlgebra Q]

/-- Four-branch piecewise binary relation $\theta_{x, y}$ on a quasi-Boolean algebra `Q`. -/
@[expose] def flatPairRel (x y a b : Q) : Prop :=
  (x = xᶜ ∧ y = yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))) ∨
  (x = xᶜ ∧ y ≠ yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨
    (a = yᶜ ∧ b = xᶜ) ∨ (a = y ∧ b = yᶜ) ∨ (a = yᶜ ∧ b = y))) ∨
  (x ≠ xᶜ ∧ y = yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨
    (a = yᶜ ∧ b = xᶜ) ∨ (a = x ∧ b = xᶜ) ∨ (a = xᶜ ∧ b = x))) ∨
  (x ≠ xᶜ ∧ y ≠ yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨
    (a = yᶜ ∧ b = xᶜ) ∨ (a = x ∧ b = xᶜ) ∨ (a = xᶜ ∧ b = x) ∨ (a = y ∧ b = yᶜ) ∨
    (a = yᶜ ∧ b = y) ∨ (a = x ∧ b = yᶜ) ∨ (a = yᶜ ∧ b = x) ∨ (a = xᶜ ∧ b = y) ∨ (a = y ∧ b = xᶜ)))

theorem flatPairRel_def (x y a b : Q) :
    flatPairRel x y a b =
      ((x = xᶜ ∧ y = yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))) ∨
      (x = xᶜ ∧ y ≠ yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨
        (a = yᶜ ∧ b = xᶜ) ∨ (a = y ∧ b = yᶜ) ∨ (a = yᶜ ∧ b = y))) ∨
      (x ≠ xᶜ ∧ y = yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨
        (a = yᶜ ∧ b = xᶜ) ∨ (a = x ∧ b = xᶜ) ∨ (a = xᶜ ∧ b = x))) ∨
      (x ≠ xᶜ ∧ y ≠ yᶜ ∧ (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = xᶜ ∧ b = yᶜ) ∨
        (a = yᶜ ∧ b = xᶜ) ∨ (a = x ∧ b = xᶜ) ∨ (a = xᶜ ∧ b = x) ∨ (a = y ∧ b = yᶜ) ∨
        (a = yᶜ ∧ b = y) ∨ (a = x ∧ b = yᶜ) ∨ (a = yᶜ ∧ b = x) ∨ (a = xᶜ ∧ b = y) ∨
        (a = y ∧ b = xᶜ)))) := rfl

theorem flatPairRel_iff {x y a b : Q} :
    flatPairRel x y a b ↔
      a = b ∨ (a ∈ ({x, xᶜ, y, yᶜ} : Set Q) ∧ b ∈ ({x, xᶜ, y, yᶜ} : Set Q)) := by
  rw [flatPairRel_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind

/-- The four-branch relation `flatPairRel x y` is an equivalence relation on `Q`. -/
theorem equivalence_flatPairRel (x y : Q) : Equivalence (flatPairRel x y) := by
  refine ⟨fun _ ↦ flatPairRel_iff.mpr (Or.inl rfl), fun hab ↦ ?_, fun hab hbc ↦ ?_⟩
  · rw [flatPairRel_iff] at hab ⊢; exact hab.imp Eq.symm And.symm
  · rw [flatPairRel_iff] at hab hbc ⊢; grind

/-- Pointwise congruence $\theta_{x, y}$ on a flat quasi-Boolean algebra `Q`. -/
@[expose] def flatPairCon (hQ : IsFlat Q) (x y : Q) : QBCon Q where
  r := flatPairRel x y
  iseqv := equivalence_flatPairRel x y
  sup' _ _ := flatPairRel_iff.mpr (Or.inl
    ((sup_eq_bot_of_isFlat hQ _ _).trans (sup_eq_bot_of_isFlat hQ _ _).symm))
  inf' _ _ := flatPairRel_iff.mpr (Or.inl
    ((inf_eq_bot_of_isFlat hQ _ _).trans (inf_eq_bot_of_isFlat hQ _ _).symm))
  compl' := by
    intro a b hab; rw [flatPairRel_iff] at hab ⊢
    rcases hab with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by rcases ha with rfl | rfl | rfl | rfl <;> simp,
        by rcases hb with rfl | rfl | rfl | rfl <;> simp⟩

@[simp, grind =] theorem flatPairCon_apply (hQ : IsFlat Q) (x y a b : Q) :
    flatPairCon hQ x y a b ↔ flatPairRel x y a b := Iff.rfl

theorem bot_lt_flatPairCon_of_ne (hQ : IsFlat Q) {x y : Q} (hxy : x ≠ y) :
    ⊥ < flatPairCon hQ x y :=
  lt_of_le_not_ge bot_le fun h ↦ hxy (h (flatPairRel_iff.mpr (Or.inr ⟨by simp, by simp⟩)))

/-- Sharp criterion for `flatPairCon hQ x y` to coincide with the least congruence containing
`(x, y)`. -/
theorem flatPairCon_eq_qbConGen_iff (hQ : IsFlat Q) (x y : Q) :
    flatPairCon hQ x y = qbConGen (fun a b ↦ a = x ∧ b = y) ↔
      x = xᶜ ∨ y = yᶜ ∨ y = xᶜ := by
  let g := qbConGen (fun a b : Q ↦ a = x ∧ b = y)
  have hg_le : g ≤ flatPairCon hQ x y := qbConGen_le fun _ _ ⟨ha, hb⟩ ↦
    ha ▸ hb ▸ flatPairRel_iff.mpr (Or.inr ⟨by simp, by simp⟩)
  have hxy_g : g x y := le_qbConGen ⟨rfl, rfl⟩
  refine ⟨fun heq ↦ ?_, fun hcond ↦ le_antisymm ?_ hg_le⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hx, hy, hyxc⟩
    have hxyc : x ≠ yᶜ := fun h ↦ hyxc (by simpa using congrArg Compl.compl h.symm)
    let sepCon : QBCon Q :=
      { r := fun a b ↦ a = b ∨ (a ∈ ({x, y} : Set Q) ∧ b ∈ ({x, y} : Set Q)) ∨
          (a ∈ ({xᶜ, yᶜ} : Set Q) ∧ b ∈ ({xᶜ, yᶜ} : Set Q))
        iseqv := ⟨fun _ ↦ Or.inl rfl,
          fun h ↦ h.imp Eq.symm fun h' ↦ h'.imp And.symm And.symm,
          fun h₁ h₂ ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *; grind⟩
        sup' := fun _ _ ↦ Or.inl
          ((sup_eq_bot_of_isFlat hQ _ _).trans (sup_eq_bot_of_isFlat hQ _ _).symm)
        inf' := fun _ _ ↦ Or.inl
          ((inf_eq_bot_of_isFlat hQ _ _).trans (inf_eq_bot_of_isFlat hQ _ _).symm)
        compl' := fun
          | Or.inl h => Or.inl (congrArg Compl.compl h)
          | Or.inr (Or.inl ⟨ha, hb⟩) => Or.inr (Or.inr
              ⟨by rcases ha with rfl | rfl <;> simp, by rcases hb with rfl | rfl <;> simp⟩)
          | Or.inr (Or.inr ⟨ha, hb⟩) => Or.inr (Or.inl
              ⟨by rcases ha with rfl | rfl <;> simp, by rcases hb with rfl | rfl <;> simp⟩) }
    have hg_sep : g ≤ sepCon := qbConGen_le fun _ _ ⟨ha, hb⟩ ↦
      ha ▸ hb ▸ Or.inr (Or.inl ⟨by simp, by simp⟩)
    have hxxc_sep : sepCon x xᶜ := hg_sep ((QBCon.ext_iff.mp heq x xᶜ).mp
      (flatPairRel_iff.mpr (Or.inr ⟨by simp, by simp⟩)))
    rcases hxxc_sep with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact hx h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; grind
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; grind
  · have hxxc_g : g x xᶜ := hcond.elim (fun hx ↦ hx ▸ g.refl x) fun h' ↦
      h'.elim (fun hy ↦ g.trans (hy ▸ hxy_g) (g.symm (g.compl hxy_g))) (fun hyxc ↦ hyxc ▸ hxy_g)
    have hmem_g {u : Q} (hu : u ∈ ({x, xᶜ, y, yᶜ} : Set Q)) : g u x := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with hu | hu | hu | hu
      · exact hu ▸ g.refl x
      · exact hu ▸ g.symm hxxc_g
      · exact hu ▸ g.symm hxy_g
      · exact hu ▸ g.trans (g.symm (g.compl hxy_g)) (g.symm hxxc_g)
    exact fun a _ hab ↦ match flatPairRel_iff.mp hab with
      | Or.inl h => h ▸ g.refl a | Or.inr ⟨ha, hb⟩ => g.trans (hmem_g ha) (g.symm (hmem_g hb))

end FlatPointwise

/-- Counterexample on `F5`: `qbConGen (a = .g ∧ b = .h) < flatPairCon F5.isFlat_F5 .g .h`. -/
theorem f5_counterexample_remark5_2 :
    IsIrregular F5.g ∧ IsIrregular F5.h ∧ F5.g ≠ F5.h ∧
      qbConGen (fun a b : F5 ↦ a = .g ∧ b = .h) < flatPairCon F5.isFlat_F5 .g .h := by
  have hle : qbConGen (fun a b : F5 ↦ a = .g ∧ b = .h) ≤ flatPairCon F5.isFlat_F5 .g .h :=
    qbConGen_le fun _ _ ⟨ha, hb⟩ ↦ ha ▸ hb ▸ flatPairRel_iff.mpr (Or.inr ⟨by simp, by simp⟩)
  have hne : qbConGen (fun a b : F5 ↦ a = .g ∧ b = .h) ≠ flatPairCon F5.isFlat_F5 .g .h :=
    fun heq ↦ by
      rcases (flatPairCon_eq_qbConGen_iff F5.isFlat_F5 .g .h).mp heq.symm with h | h | h <;>
        revert h <;> decide
  exact ⟨by rw [isIrregular_iff, isRegular_iff]; decide,
    by rw [isIrregular_iff, isRegular_iff]; decide, by decide, lt_of_le_of_ne hle hne⟩

/-! ### 4. Congruence decomposition on flat quasi-Boolean algebras -/

section FlatDecomposition
variable {Q : Type*} [QuasiBooleanAlgebra Q]

theorem subsingleton_regularSubalgebra_of_isFlat (hQ : IsFlat Q) :
    Subsingleton (RegularSubalgebra Q) :=
  ⟨fun r₁ r₂ ↦ RegularSubalgebra.ext <|
    ((isRegular_iff_eq_bot_of_isFlat hQ).mp r₁.property).trans
      ((isRegular_iff_eq_bot_of_isFlat hQ).mp r₂.property).symm⟩

/-- In a flat quasi-Boolean algebra `Q`, there is a unique congruence on `RegularSubalgebra Q`. -/
theorem subsingleton_qbCon_regularSubalgebra_of_isFlat (hQ : IsFlat Q) :
    Subsingleton (QBCon (RegularSubalgebra Q)) := by
  have hsub := subsingleton_regularSubalgebra_of_isFlat hQ
  refine ⟨fun θ₁ θ₂ ↦ QBCon.ext fun x y ↦ ?_⟩
  cases hsub.elim x y; exact ⟨fun _ ↦ θ₂.refl x, fun _ ↦ θ₁.refl x⟩

theorem eq_bot_of_isFlat_regularCon (hQ : IsFlat Q) (θ : QBCon (RegularSubalgebra Q)) : θ = ⊥ :=
  (subsingleton_qbCon_regularSubalgebra_of_isFlat hQ).elim θ ⊥

end FlatDecomposition

/-- The subtype carrier $\mathscr{IR}(Q)$ of irregular elements of a quasi-Boolean algebra `Q`. -/
abbrev IrregularElem (Q : Type*) [QuasiBooleanAlgebra Q] : Type _ := {x : Q // IsIrregular x}
/-- Involutive complementation on `IrregularElem Q` induced by `Compl.compl` on `Q`. -/
@[expose] def IrregularElem.compl {Q : Type*} [QuasiBooleanAlgebra Q] (a : IrregularElem Q) :
    IrregularElem Q := ⟨a.valᶜ, a.property.compl⟩
@[simp, grind =] theorem IrregularElem.compl_val {Q : Type*} [QuasiBooleanAlgebra Q]
    (a : IrregularElem Q) : a.compl.val = a.valᶜ := rfl
@[simp, grind =] theorem IrregularElem.compl_compl {Q : Type*} [QuasiBooleanAlgebra Q]
    (a : IrregularElem Q) : a.compl.compl = a := Subtype.ext (QuasiBooleanAlgebra.compl_compl a.val)
theorem IrregularElem.compl_involutive {Q : Type*} [QuasiBooleanAlgebra Q] :
    Function.Involutive (IrregularElem.compl (Q := Q)) := IrregularElem.compl_compl

/-- Equivalence relation $\theta \cap \mathscr{IR}(Q)^2$ induced on `IrregularElem Q`. -/
@[expose] def irregSetoidOfCon {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q) :
    Setoid (IrregularElem Q) :=
  ⟨fun a b ↦ θ a.val b.val, ⟨fun a ↦ θ.refl a.val, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩⟩
@[simp] theorem irregSetoidOfCon_rel {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q)
    (a b : IrregularElem Q) : (irregSetoidOfCon θ).r a b ↔ θ a.val b.val := Iff.rfl
theorem irregSetoidOfCon_compl_iff {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q)
    (a b : IrregularElem Q) :
    (irregSetoidOfCon θ).r a.compl b.compl ↔ (irregSetoidOfCon θ).r a b := θ.compl_iff

/-- Congruence $\Delta_{\mathscr{R}(Q)} \cup \theta_{\mathscr{IR}(Q)}$ on a flat `QB`-algebra. -/
@[expose] def flatDecompCon {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsFlat Q)
    (θ_IR : Setoid (IrregularElem Q))
    (hcompl : ∀ a b : IrregularElem Q, θ_IR.r a.compl b.compl ↔ θ_IR.r a b) : QBCon Q where
  r a b := (a = ⊥ ∧ b = ⊥) ∨ ∃ (ha : IsIrregular a) (hb : IsIrregular b), θ_IR.r ⟨a, ha⟩ ⟨b, hb⟩
  iseqv := ⟨fun a ↦ (Classical.em (IsRegular a)).elim
      (fun ha ↦ let ha0 := (isRegular_iff_eq_bot_of_isFlat hQ).mp ha; Or.inl ⟨ha0, ha0⟩)
      (fun ha ↦ Or.inr ⟨ha, ha, θ_IR.iseqv.refl ⟨a, ha⟩⟩),
    fun | Or.inl ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩
        | Or.inr ⟨ha, hb, hab⟩ => Or.inr ⟨hb, ha, θ_IR.iseqv.symm hab⟩,
    fun h₁ h₂ ↦ match h₁, h₂ with
      | Or.inl ⟨ha, _⟩, Or.inl ⟨_, hc⟩ => Or.inl ⟨ha, hc⟩
      | Or.inl ⟨_, hb0⟩, Or.inr ⟨hb', _, _⟩ => False.elim (hb' (hb0 ▸ isRegular_bot))
      | Or.inr ⟨_, hb, _⟩, Or.inl ⟨hb0, _⟩ => False.elim (hb (hb0 ▸ isRegular_bot))
      | Or.inr ⟨ha, _, h₁⟩, Or.inr ⟨_, hc, h₂⟩ => Or.inr ⟨ha, hc, θ_IR.iseqv.trans h₁ h₂⟩⟩
  sup' _ _ := Or.inl ⟨sup_eq_bot_of_isFlat hQ _ _, sup_eq_bot_of_isFlat hQ _ _⟩
  inf' _ _ := Or.inl ⟨inf_eq_bot_of_isFlat hQ _ _, inf_eq_bot_of_isFlat hQ _ _⟩
  compl' := by
    rintro a b (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩)
    · have h0 : (⊥ : Q)ᶜ = ⊥ := compl_bot_eq_top.trans ((isFlat_iff Q).mp hQ)
      exact Or.inl ⟨h0, h0⟩
    · exact Or.inr ⟨ha.compl, hb.compl, (hcompl ⟨a, ha⟩ ⟨b, hb⟩).mpr hab⟩

@[simp, grind =] theorem flatDecompCon_apply {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsFlat Q)
    (θ_IR : Setoid (IrregularElem Q))
    (hcompl : ∀ a b : IrregularElem Q, θ_IR.r a.compl b.compl ↔ θ_IR.r a b) (a b : Q) :
    flatDecompCon hQ θ_IR hcompl a b ↔ (a = ⊥ ∧ b = ⊥) ∨
      ∃ (ha : IsIrregular a) (hb : IsIrregular b), θ_IR.r ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl

theorem flatPairCon_eq_flatDecompCon {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsFlat Q)
    {x y : Q} (hx : IsIrregular x) (hy : IsIrregular y) :
    flatPairCon hQ x y = flatDecompCon hQ (irregSetoidOfCon (flatPairCon hQ x y))
      (irregSetoidOfCon_compl_iff (flatPairCon hQ x y)) := by
  have hnot_bot {u : Q} (hu : u ∈ ({x, xᶜ, y, yᶜ} : Set Q)) : u ≠ ⊥ := fun h0 ↦ by
    have hreg : IsRegular u := h0 ▸ isRegular_bot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hx hreg
    · exact hx.compl hreg
    · exact hy hreg
    · exact hy.compl hreg
  ext a b; rw [flatDecompCon_apply, flatPairCon_apply, flatPairRel_iff]
  refine ⟨?_, fun | Or.inl ⟨ha0, hb0⟩ => Or.inl (ha0.trans hb0.symm)
                  | Or.inr ⟨_, _, hab⟩ => flatPairRel_iff.mp hab⟩
  rintro (rfl | ⟨haS, hbS⟩)
  · exact (Classical.em (IsRegular a)).elim
      (fun ha ↦ let ha0 := (isRegular_iff_eq_bot_of_isFlat hQ).mp ha; Or.inl ⟨ha0, ha0⟩)
      (fun ha ↦ Or.inr ⟨ha, ha, flatPairRel_iff.mpr (Or.inl rfl)⟩)
  · exact Or.inr ⟨fun hr ↦ hnot_bot haS ((isRegular_iff_eq_bot_of_isFlat hQ).mp hr),
      fun hr ↦ hnot_bot hbS ((isRegular_iff_eq_bot_of_isFlat hQ).mp hr),
      flatPairRel_iff.mpr (Or.inr ⟨haS, hbS⟩)⟩

/-! ### 5. Congruence characterization and decomposition on non-flat quasi-Boolean algebras -/

/-- Union $\mathrm{cl}(S) = \bigcup_{t \in S} \mathrm{cl}(t)$ of clouds over `S : Set Q`. -/
@[expose] def cloudUnion {Q : Type*} [QuasiBooleanAlgebra Q] (S : Set Q) : Set Q := ⋃ t ∈ S, cloud t
theorem cloudUnion_def {Q : Type*} [QuasiBooleanAlgebra Q] (S : Set Q) :
    cloudUnion S = ⋃ t ∈ S, cloud t := rfl
@[grind =] theorem mem_cloudUnion_iff {Q : Type*} [QuasiBooleanAlgebra Q] {S : Set Q}
    {z : Q} : z ∈ cloudUnion S ↔ ∃ t ∈ S, z ∈ cloud t := by simp [cloudUnion_def]

/-- Equivalence class $k / \theta_{\mathscr{R}(Q)}$ of `k : RegularSubalgebra Q` as a subset of
`Q`. -/
@[expose] def regClassSet {Q : Type*} [QuasiBooleanAlgebra Q] (θ_R : QBCon (RegularSubalgebra Q))
    (k : RegularSubalgebra Q) : Set Q := {x : Q | ∃ rx : RegularSubalgebra Q, rx.val = x ∧ θ_R rx k}
theorem regClassSet_def {Q : Type*} [QuasiBooleanAlgebra Q] (θ_R : QBCon (RegularSubalgebra Q))
    (k : RegularSubalgebra Q) :
    regClassSet θ_R k = {x : Q | ∃ rx : RegularSubalgebra Q, rx.val = x ∧ θ_R rx k} := rfl
@[grind =] theorem mem_regClassSet_iff {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_R : QBCon (RegularSubalgebra Q)} {k : RegularSubalgebra Q} {x : Q} :
    x ∈ regClassSet θ_R k ↔ ∃ rx : RegularSubalgebra Q, rx.val = x ∧ θ_R rx k := Iff.rfl

@[grind =] theorem mem_cloudUnion_regClassSet_iff {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_R : QBCon (RegularSubalgebra Q)} {k : RegularSubalgebra Q} {z : Q} :
    z ∈ cloudUnion (regClassSet θ_R k) ↔ θ_R (toRegSup z) k := by
  rw [mem_cloudUnion_iff]
  refine ⟨?_, fun h ↦ ⟨z ⊔ z, ⟨toRegSup z, rfl, h⟩, by rw [mem_cloud_iff, sup_idem_of_sup]⟩⟩
  rintro ⟨_, ⟨rx, rfl, hrx⟩, hz⟩
  have hzeq : toRegSup z = rx :=
    RegularSubalgebra.ext ((mem_cloud_iff.mp hz).symm.trans rx.property)
  exact hzeq ▸ hrx

theorem exists_mem_cloudUnion_regClassSet_iff {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_R : QBCon (RegularSubalgebra Q)} {u v : Q} :
    (∃ k : RegularSubalgebra Q,
      u ∈ cloudUnion (regClassSet θ_R k) ∧ v ∈ cloudUnion (regClassSet θ_R k)) ↔
      θ_R (toRegSup u) (toRegSup v) := by
  simp only [mem_cloudUnion_regClassSet_iff]
  exact ⟨fun ⟨_, hu, hv⟩ ↦ θ_R.trans hu (θ_R.symm hv),
    fun h ↦ ⟨toRegSup v, h, θ_R.refl (toRegSup v)⟩⟩

/-- Quotient carrier $\mathscr{IR}(Q) / \theta_{\mathscr{IR}(Q)}$ of `IrregularElem Q`. -/
@[expose] def IrregQuot {Q : Type*} [QuasiBooleanAlgebra Q] (θ_IR : Setoid (IrregularElem Q)) :
    Type _ :=
  _root_.Quotient θ_IR
/-- Canonical quotient map `IrregularElem Q → IrregQuot θ_IR`. -/
@[expose] def IrregQuot.mk {Q : Type*} [QuasiBooleanAlgebra Q] (θ_IR : Setoid (IrregularElem Q))
    (a : IrregularElem Q) : IrregQuot θ_IR := _root_.Quotient.mk θ_IR a
@[simp, grind =] theorem IrregQuot.mk_eq_iff {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_IR : Setoid (IrregularElem Q)} {a b : IrregularElem Q} :
    IrregQuot.mk θ_IR a = IrregQuot.mk θ_IR b ↔ θ_IR.r a b := _root_.Quotient.eq
@[elab_as_elim] theorem IrregQuot.ind {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_IR : Setoid (IrregularElem Q)} {motive : IrregQuot θ_IR → Prop}
    (h : ∀ a : IrregularElem Q, motive (IrregQuot.mk θ_IR a)) (q : IrregQuot θ_IR) : motive q :=
  _root_.Quotient.inductionOn q h

/-- Induced involutive complement operation on `IrregQuot θ_IR`. -/
@[expose] def irregQuotCompl {Q : Type*} [QuasiBooleanAlgebra Q] {θ_IR : Setoid (IrregularElem Q)}
    (hcompl : ∀ a b : IrregularElem Q, θ_IR.r a.compl b.compl ↔ θ_IR.r a b) :
    IrregQuot θ_IR → IrregQuot θ_IR :=
  _root_.Quotient.map IrregularElem.compl fun a b h ↦ (hcompl a b).mpr h
@[simp, grind =] theorem irregQuotCompl_mk {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_IR : Setoid (IrregularElem Q)}
    (hcompl : ∀ a b : IrregularElem Q, θ_IR.r a.compl b.compl ↔ θ_IR.r a b)
    (a : IrregularElem Q) :
    irregQuotCompl hcompl (IrregQuot.mk θ_IR a) = IrregQuot.mk θ_IR a.compl := rfl
@[simp, grind =] theorem irregQuotCompl_irregQuotCompl {Q : Type*} [QuasiBooleanAlgebra Q]
    {θ_IR : Setoid (IrregularElem Q)}
    (hcompl : ∀ a b : IrregularElem Q, θ_IR.r a.compl b.compl ↔ θ_IR.r a b)
    (q : IrregQuot θ_IR) :
    irregQuotCompl hcompl (irregQuotCompl hcompl q) = q := IrregQuot.ind (fun _ ↦ by simp) q

theorem compl_mem_of_complSet_eq {α : Type*} [QuasiBooleanAlgebra α] {X : Set α}
    (hX : complSet X = X) {c : α} (hc : c ∈ X) : cᶜ ∈ X := by
  rw [← hX, mem_complSet_iff, QuasiBooleanAlgebra.compl_compl]; exact hc

/-- Structural congruence decomposition data `(C1)–(C2)` on a quasi-Boolean algebra `Q`. -/
structure CongruenceDecompData (Q : Type*) [QuasiBooleanAlgebra Q] where
  /-- Congruence $\theta_{\mathscr{R}(Q)}$ on the regular Boolean subalgebra. -/
  θR : QBCon (RegularSubalgebra Q)
  /-- Equivalence relation $\theta_{\mathscr{IR}(Q)}$ on irregular elements. -/
  θIR : Setoid (IrregularElem Q)
  /-- Complement invariance $\theta_{\mathscr{IR}(Q)}^\ast = \theta_{\mathscr{IR}(Q)}$ (`(C1)`). -/
  compl_inv : ∀ a b : IrregularElem Q, θIR.r a.compl b.compl ↔ θIR.r a b
  /-- Cloud-class inclusion (`(C1)`). -/
  cloud_sub : ∀ a b : IrregularElem Q, θIR.r a b → ∃ k : RegularSubalgebra Q,
    a.val ∈ cloudUnion (regClassSet θR k) ∧ b.val ∈ cloudUnion (regClassSet θR k)
  /-- Complement-invariant subset $X \subseteq \mathscr{R}(Q)/\theta_{\mathscr{R}(Q)}$ (`(C2)`). -/
  X : Set θR.Quotient
  /-- Complement closure $X^\ast = X$ (`(C2)`). -/
  hX : complSet X = X
  /-- Linking map $f : X \to \mathscr{IR}(Q) / \theta_{\mathscr{IR}(Q)}$ (`(C2)`). -/
  f : X → IrregQuot θIR
  /-- Injectivity of `f` (`(C2)`). -/
  hf_inj : Function.Injective f
  /-- Compatibility of `f` with complementation (`(C2)`). -/
  hf_compl : ∀ c : X, f ⟨c.1ᶜ, compl_mem_of_complSet_eq hX c.2⟩ = irregQuotCompl compl_inv (f c)
  /-- Cloud compatibility for `f` (`(C2)`). -/
  hf_cloud : ∀ c : X, ∃ (x : RegularSubalgebra Q) (y : IrregularElem Q),
    θR.mkQuot x = c.1 ∧ y.val ∈ cloud x.val ∧ IrregQuot.mk θIR y = f c

namespace CongruenceDecompData

section General
variable {Q : Type*} [QuasiBooleanAlgebra Q] (D : CongruenceDecompData Q)

theorem theta_R_toRegSup_of_theta_IR {a b : IrregularElem Q} (h : D.θIR.r a b) :
    D.θR (toRegSup a.val) (toRegSup b.val) :=
  exists_mem_cloudUnion_regClassSet_iff.mp (D.cloud_sub a b h)

/-- Regular component $\theta_{\mathscr{R}(Q)}$ viewed as a binary relation on `Q`. -/
@[expose] def regRel (a b : Q) : Prop :=
  ∃ (ha : IsRegular a) (hb : IsRegular b), D.θR ⟨a, ha⟩ ⟨b, hb⟩
/-- Irregular component $\theta_{\mathscr{IR}(Q)}$ viewed as a binary relation on `Q`. -/
@[expose] def irregRel (a b : Q) : Prop :=
  ∃ (ha : IsIrregular a) (hb : IsIrregular b), D.θIR.r ⟨a, ha⟩ ⟨b, hb⟩
/-- Cross-component $\theta_{\mathscr{R}(Q) \times \mathscr{IR}(Q)}$ (`(C3)`). -/
@[expose] def crossRel (a b : Q) : Prop :=
  (∃ (ha : IsRegular a) (hb : IsIrregular b) (hc : D.θR.mkQuot ⟨a, ha⟩ ∈ D.X),
    IrregQuot.mk D.θIR ⟨b, hb⟩ = D.f ⟨D.θR.mkQuot ⟨a, ha⟩, hc⟩) ∨
  (∃ (ha : IsIrregular a) (hb : IsRegular b) (hc : D.θR.mkQuot ⟨b, hb⟩ ∈ D.X),
    IrregQuot.mk D.θIR ⟨a, ha⟩ = D.f ⟨D.θR.mkQuot ⟨b, hb⟩, hc⟩)

theorem crossRel_iff_exists_class (a b : Q) :
    D.crossRel a b ↔ ∃ c : D.X,
      ((∃ ha : IsRegular a, D.θR.mkQuot ⟨a, ha⟩ = c.1) ∧
        (∃ hb : IsIrregular b, IrregQuot.mk D.θIR ⟨b, hb⟩ = D.f c)) ∨
      ((∃ ha : IsIrregular a, IrregQuot.mk D.θIR ⟨a, ha⟩ = D.f c) ∧
        (∃ hb : IsRegular b, D.θR.mkQuot ⟨b, hb⟩ = c.1)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨ha, hb, hc, hbf⟩ | ⟨ha, hb, hc, haf⟩)
    · exact ⟨⟨D.θR.mkQuot ⟨a, ha⟩, hc⟩, Or.inl ⟨⟨ha, rfl⟩, ⟨hb, hbf⟩⟩⟩
    · exact ⟨⟨D.θR.mkQuot ⟨b, hb⟩, hc⟩, Or.inr ⟨⟨ha, haf⟩, ⟨hb, rfl⟩⟩⟩
  · rintro ⟨⟨_, hc⟩, (⟨⟨ha, hca⟩, ⟨hb, hbf⟩⟩ | ⟨⟨ha, haf⟩, ⟨hb, hcb⟩⟩)⟩
    · subst hca; exact Or.inl ⟨ha, hb, hc, hbf⟩
    · subst hcb; exact Or.inr ⟨ha, hb, hc, haf⟩

/-- Combined relation $\theta = \theta_{\mathscr{R}(Q)} \cup \theta_{\mathscr{IR}(Q)} \cup
\theta_{\mathscr{R}(Q) \times \mathscr{IR}(Q)}$ on `Q`. -/
@[expose] def decompRel (a b : Q) : Prop := D.regRel a b ∨ D.irregRel a b ∨ D.crossRel a b
theorem decompRel_def (a b : Q) :
    D.decompRel a b = (D.regRel a b ∨ D.irregRel a b ∨ D.crossRel a b) := rfl
private lemma crossRel_symm {a b : Q} (h : D.crossRel a b) : D.crossRel b a := by
  rcases h with ⟨ha, hb, hc, h⟩ | ⟨ha, hb, hc, h⟩
  · exact Or.inr ⟨hb, ha, hc, h⟩
  · exact Or.inl ⟨hb, ha, hc, h⟩

/-- The combined relation `D.decompRel` is an equivalence relation on `Q`. -/
theorem equivalence_decompRel : Equivalence D.decompRel := by
  have hreg_cross {a b c : Q} {ha : IsRegular a} {hb : IsRegular b} (h₁ : D.θR ⟨a, ha⟩ ⟨b, hb⟩)
      (h₂ : D.crossRel b c) : D.crossRel a c := by
    rcases h₂ with ⟨hb', hc, hcb, hcf⟩ | ⟨hb', _, _, _⟩
    · have hmk : D.θR.mkQuot ⟨a, ha⟩ = D.θR.mkQuot ⟨b, hb'⟩ := QBCon.mkQuot_eq_iff.mpr h₁
      have hca : D.θR.mkQuot ⟨a, ha⟩ ∈ D.X := hmk ▸ hcb
      exact Or.inl ⟨ha, hc, hca, hcf.trans (congrArg D.f (Subtype.ext hmk.symm))⟩
    · exact False.elim (hb' hb)
  have hirreg_cross {a b c : Q} {ha : IsIrregular a} {hb : IsIrregular b}
      (h₁ : D.θIR.r ⟨a, ha⟩ ⟨b, hb⟩) (h₂ : D.crossRel b c) : D.crossRel a c := by
    rcases h₂ with ⟨hb', _, _, _⟩ | ⟨hb', hc, hcc, hbf⟩
    · exact False.elim (hb hb')
    · exact Or.inr ⟨ha, hc, hcc, (IrregQuot.mk_eq_iff.mpr h₁).trans hbf⟩
  refine ⟨fun a ↦ (Classical.em (IsRegular a)).elim
    (fun ha ↦ Or.inl ⟨ha, ha, D.θR.refl ⟨a, ha⟩⟩)
    (fun ha ↦ Or.inr (Or.inl ⟨ha, ha, D.θIR.iseqv.refl ⟨a, ha⟩⟩)), ?_, ?_⟩
  · rintro a b (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | h)
    · exact Or.inl ⟨hb, ha, D.θR.symm h⟩
    · exact Or.inr (Or.inl ⟨hb, ha, D.θIR.iseqv.symm h⟩)
    · exact Or.inr (Or.inr (D.crossRel_symm h))
  · rintro a b c (⟨ha, hb, h₁⟩ | ⟨ha, hb, h₁⟩ | h₁) h₂
    · rcases h₂ with ⟨_, hc, h₂⟩ | ⟨hb', _, _⟩ | h₂
      · exact Or.inl ⟨ha, hc, D.θR.trans h₁ h₂⟩
      · exact False.elim (hb' hb)
      · exact Or.inr (Or.inr (hreg_cross h₁ h₂))
    · rcases h₂ with ⟨hb', _, _⟩ | ⟨_, hc, h₂⟩ | h₂
      · exact False.elim (hb hb')
      · exact Or.inr (Or.inl ⟨ha, hc, D.θIR.iseqv.trans h₁ h₂⟩)
      · exact Or.inr (Or.inr (hirreg_cross h₁ h₂))
    · rcases h₂ with ⟨hb', hc, h₂⟩ | ⟨hb', hc, h₂⟩ | h₂
      · exact Or.inr (Or.inr (D.crossRel_symm (hreg_cross (D.θR.symm h₂) (D.crossRel_symm h₁))))
      · exact Or.inr (Or.inr (D.crossRel_symm
          (hirreg_cross (D.θIR.iseqv.symm h₂) (D.crossRel_symm h₁))))
      · rcases h₁, h₂ with ⟨⟨ha, hb, _, hbf⟩ | ⟨ha, hb, hcb, haf⟩,
                            ⟨hb', hc, hcb', hcf⟩ | ⟨hb'', hc, _, hbf'⟩⟩
        · exact False.elim (hb hb')
        · exact Or.inl ⟨ha, hc,
            QBCon.mkQuot_eq_iff.mp (congrArg Subtype.val (D.hf_inj (hbf.symm.trans hbf')))⟩
        · have hsub : (⟨D.θR.mkQuot ⟨b, hb⟩, hcb⟩ : D.X) = ⟨D.θR.mkQuot ⟨b, hb'⟩, hcb'⟩ :=
            Subtype.ext rfl
          exact Or.inr (Or.inl ⟨ha, hc,
            IrregQuot.mk_eq_iff.mp (haf.trans ((congrArg D.f hsub).trans hcf.symm))⟩)
        · exact False.elim (hb'' hb)

private lemma theta_R_toRegSup_left {a b : Q} (ha : IsRegular a) (hb : IsIrregular b)
    (hca : D.θR.mkQuot ⟨a, ha⟩ ∈ D.X)
    (hbf : IrregQuot.mk D.θIR ⟨b, hb⟩ = D.f ⟨D.θR.mkQuot ⟨a, ha⟩, hca⟩) :
    D.θR (toRegSup a) (toRegSup b) := by
  rcases D.hf_cloud ⟨D.θR.mkQuot ⟨a, ha⟩, hca⟩ with ⟨x, y, hxa, hyx, hyf⟩
  have hsup_by := D.theta_R_toRegSup_of_theta_IR (IrregQuot.mk_eq_iff.mp (hbf.trans hyf.symm))
  have hy_eq : toRegSup y.val = x :=
    RegularSubalgebra.ext ((mem_cloud_iff.mp hyx).symm.trans x.property)
  have ha_eq : toRegSup a = ⟨a, ha⟩ := RegularSubalgebra.ext ha
  rw [ha_eq]
  exact D.θR.trans (D.θR.symm (QBCon.mkQuot_eq_iff.mp hxa)) (D.θR.symm (hy_eq ▸ hsup_by))

private lemma theta_R_toRegSup_of_decompRel {a b : Q} (hab : D.decompRel a b) :
    D.θR (toRegSup a) (toRegSup b) := by
  rcases hab with ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | (⟨ha, hb, hca, hbf⟩ | ⟨ha, hb, hcb, haf⟩)
  · have ha_eq : toRegSup a = ⟨a, ha⟩ := RegularSubalgebra.ext ha
    have hb_eq : toRegSup b = ⟨b, hb⟩ := RegularSubalgebra.ext hb
    rwa [ha_eq, hb_eq]
  · exact D.theta_R_toRegSup_of_theta_IR h
  · exact D.theta_R_toRegSup_left ha hb hca hbf
  · exact D.θR.symm (D.theta_R_toRegSup_left hb ha hcb haf)

private lemma crossRel_compl_left {a b : Q} (ha : IsRegular a) (hb : IsIrregular b)
    (hca : D.θR.mkQuot ⟨a, ha⟩ ∈ D.X)
    (hbf : IrregQuot.mk D.θIR ⟨b, hb⟩ = D.f ⟨D.θR.mkQuot ⟨a, ha⟩, hca⟩) :
    D.crossRel aᶜ bᶜ := by
  have hmk : D.θR.mkQuot ⟨aᶜ, ha.compl⟩ = (D.θR.mkQuot ⟨a, ha⟩)ᶜ :=
    QBHomClass.map_compl D.θR.mkQuot ⟨a, ha⟩
  have hca' : D.θR.mkQuot ⟨aᶜ, ha.compl⟩ ∈ D.X := hmk ▸ compl_mem_of_complSet_eq D.hX hca
  have hsub : (⟨D.θR.mkQuot ⟨aᶜ, ha.compl⟩, hca'⟩ : D.X) =
      ⟨(D.θR.mkQuot ⟨a, ha⟩)ᶜ, compl_mem_of_complSet_eq D.hX hca⟩ := Subtype.ext hmk
  refine Or.inl ⟨ha.compl, hb.compl, hca', ?_⟩
  rw [hsub, D.hf_compl ⟨D.θR.mkQuot ⟨a, ha⟩, hca⟩, ← hbf, irregQuotCompl_mk]; rfl

/-- Congruence $\theta = \theta_{\mathscr{R}(Q)} \cup \theta_{\mathscr{IR}(Q)} \cup
\theta_{\mathscr{R}(Q) \times \mathscr{IR}(Q)}$ on `Q` synthesized from `D`. -/
@[expose] def decompCon : QBCon Q where
  r := D.decompRel
  iseqv := D.equivalence_decompRel
  sup' := by
    intro a b c d h₁ h₂; refine Or.inl ⟨isRegular_sup a c, isRegular_sup b d, ?_⟩
    have hl : (⟨a ⊔ c, isRegular_sup a c⟩ : RegularSubalgebra Q) = toRegSup a ⊔ toRegSup c :=
      RegularSubalgebra.ext (coe_toRegSup_sup a c).symm
    have hr : (⟨b ⊔ d, isRegular_sup b d⟩ : RegularSubalgebra Q) = toRegSup b ⊔ toRegSup d :=
      RegularSubalgebra.ext (coe_toRegSup_sup b d).symm
    rw [hl, hr]
    exact D.θR.sup (D.theta_R_toRegSup_of_decompRel h₁) (D.theta_R_toRegSup_of_decompRel h₂)
  inf' := by
    intro a b c d h₁ h₂; refine Or.inl ⟨isRegular_inf a c, isRegular_inf b d, ?_⟩
    have hl : (⟨a ⊓ c, isRegular_inf a c⟩ : RegularSubalgebra Q) = toRegSup a ⊓ toRegSup c :=
      RegularSubalgebra.ext (coe_toRegSup_inf a c).symm
    have hr : (⟨b ⊓ d, isRegular_inf b d⟩ : RegularSubalgebra Q) = toRegSup b ⊓ toRegSup d :=
      RegularSubalgebra.ext (coe_toRegSup_inf b d).symm
    rw [hl, hr]
    exact D.θR.inf (D.theta_R_toRegSup_of_decompRel h₁) (D.theta_R_toRegSup_of_decompRel h₂)
  compl' := by
    rintro a b (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | (⟨ha, hb, hca, hbf⟩ | ⟨ha, hb, hcb, haf⟩))
    · exact Or.inl ⟨ha.compl, hb.compl, D.θR.compl h⟩
    · exact Or.inr (Or.inl ⟨ha.compl, hb.compl, (D.compl_inv ⟨a, ha⟩ ⟨b, hb⟩).mpr h⟩)
    · exact Or.inr (Or.inr (D.crossRel_compl_left ha hb hca hbf))
    · exact Or.inr (Or.inr (D.crossRel_symm (D.crossRel_compl_left hb ha hcb haf)))

@[simp, grind =] theorem decompCon_apply (a b : Q) : D.decompCon a b ↔ D.decompRel a b := Iff.rfl
@[simp] theorem comap_decompCon_regular :
    D.decompCon.comap (QBEmbedding.regularSubtype Q).toQBHom = D.θR := by
  ext rx ry; simp only [QBCon.comap_apply, QBEmbedding.coe_toQBHom,
    QBEmbedding.regularSubtype_apply, decompCon_apply, decompRel_def]
  exact ⟨fun | Or.inl ⟨_, _, h⟩ => h | Or.inr (Or.inl ⟨hi, _, _⟩) => False.elim (hi rx.property)
             | Or.inr (Or.inr (Or.inl ⟨_, hi, _, _⟩)) => False.elim (hi ry.property)
             | Or.inr (Or.inr (Or.inr ⟨hi, _, _, _⟩)) => False.elim (hi rx.property),
         fun h ↦ Or.inl ⟨rx.property, ry.property, h⟩⟩
theorem decompCon_irreg_iff (a b : IrregularElem Q) :
    D.decompCon a.val b.val ↔ D.θIR.r a b := by
  rw [decompCon_apply, decompRel_def]
  exact ⟨fun | Or.inl ⟨hr, _, _⟩ => False.elim (a.property hr) | Or.inr (Or.inl ⟨_, _, h⟩) => h
             | Or.inr (Or.inr (Or.inl ⟨hr, _, _, _⟩)) => False.elim (a.property hr)
             | Or.inr (Or.inr (Or.inr ⟨_, hr, _, _⟩)) => False.elim (b.property hr),
         fun h ↦ Or.inr (Or.inl ⟨a.property, b.property, h⟩)⟩

end General
end CongruenceDecompData

/-- Full-domain congruence decomposition data (`X = Set.univ`), where `f` is defined on all of
`θR.Quotient`. -/
structure FullCongruenceDecompData (Q : Type*) [QuasiBooleanAlgebra Q] where
  /-- Congruence $\theta_{\mathscr{R}(Q)}$ on the regular Boolean subalgebra. -/
  θR : QBCon (RegularSubalgebra Q)
  /-- Equivalence relation $\theta_{\mathscr{IR}(Q)}$ on irregular elements. -/
  θIR : Setoid (IrregularElem Q)
  /-- Complement invariance $\theta_{\mathscr{IR}(Q)}^\ast = \theta_{\mathscr{IR}(Q)}$. -/
  compl_inv : ∀ a b : IrregularElem Q, θIR.r a.compl b.compl ↔ θIR.r a b
  /-- Cloud-class inclusion for `θIR`. -/
  cloud_sub : ∀ a b : IrregularElem Q, θIR.r a b →
    ∃ k : RegularSubalgebra Q,
      a.val ∈ cloudUnion (regClassSet θR k) ∧ b.val ∈ cloudUnion (regClassSet θR k)
  /-- Full-domain injective map $f : \mathscr{R}(Q)/\theta_{\mathscr{R}(Q)} \to
  \mathscr{IR}(Q)/\theta_{\mathscr{IR}(Q)}$. -/
  f : θR.Quotient → IrregQuot θIR
  /-- Injectivity of `f`. -/
  hf_inj : Function.Injective f
  /-- Compatibility of `f` with complementation. -/
  hf_compl : ∀ c : θR.Quotient, f cᶜ = irregQuotCompl compl_inv (f c)
  /-- Cloud compatibility for `f`. -/
  hf_cloud : ∀ c : θR.Quotient, ∃ (x : RegularSubalgebra Q) (y : IrregularElem Q),
    θR.mkQuot x = c ∧ y.val ∈ cloud x.val ∧ IrregQuot.mk θIR y = f c

namespace FullCongruenceDecompData

section Full
variable {Q : Type*} [QuasiBooleanAlgebra Q] (D : FullCongruenceDecompData Q)

/-- View `D : FullCongruenceDecompData Q` as a `CongruenceDecompData Q` with `X = Set.univ`. -/
@[expose] def toCongruenceDecompData : CongruenceDecompData Q where
  θR := D.θR; θIR := D.θIR; compl_inv := D.compl_inv; cloud_sub := D.cloud_sub
  X := Set.univ; hX := by ext; simp
  f c := D.f c.1; hf_inj _ _ h := Subtype.ext (D.hf_inj h)
  hf_compl c := D.hf_compl c.1; hf_cloud c := D.hf_cloud c.1

theorem equivalence_decompRel : Equivalence D.toCongruenceDecompData.decompRel :=
  D.toCongruenceDecompData.equivalence_decompRel
/-- Congruence on `Q` synthesized from `D : FullCongruenceDecompData Q`. -/
@[expose] def fullDecompCon : QBCon Q := D.toCongruenceDecompData.decompCon
@[simp, grind =] theorem fullDecompCon_apply (a b : Q) :
    D.fullDecompCon a b ↔ D.toCongruenceDecompData.decompRel a b := Iff.rfl

end Full
end FullCongruenceDecompData

/-- Canonical `CongruenceDecompData Q` extracted from an arbitrary congruence `θ : QBCon Q`. -/
@[expose] noncomputable def decompDataOfCon {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q) :
    CongruenceDecompData Q := by
  classical
  let θ_R : QBCon (RegularSubalgebra Q) := θ.comap (QBEmbedding.regularSubtype Q).toQBHom
  let θ_IR : Setoid (IrregularElem Q) := irregSetoidOfCon θ
  let X : Set θ_R.Quotient := {c | ∃ (x : RegularSubalgebra Q) (y : IrregularElem Q),
    θ_R.mkQuot x = c ∧ y.val ∈ cloud x.val ∧ θ x.val y.val}
  have hX_closed {c : θ_R.Quotient} (hc : c ∈ X) : cᶜ ∈ X := by
    rcases hc with ⟨x, y, rfl, hy_cloud, hxy⟩
    exact ⟨xᶜ, y.compl, QBHomClass.map_compl θ_R.mkQuot x, compl_mem_cloud_compl hy_cloud,
      θ.compl hxy⟩
  have hX : complSet X = X := Set.ext fun c ↦
    ⟨fun hc ↦ QuasiBooleanAlgebra.compl_compl c ▸ hX_closed (mem_complSet_iff.mp hc),
     fun hc ↦ mem_complSet_iff.mpr (hX_closed hc)⟩
  let f : X → IrregQuot θ_IR := fun c ↦ IrregQuot.mk θ_IR c.2.choose_spec.choose
  have hf_unique (c : X) (x : RegularSubalgebra Q) (y : IrregularElem Q)
      (hxc : θ_R.mkQuot x = c.1) (hxy : θ x.val y.val) : f c = IrregQuot.mk θ_IR y := by
    have hsp := c.2.choose_spec.choose_spec
    have hxx : θ c.2.choose.val x.val := (QBCon.mkQuot_eq_iff (θ := θ_R)).mp (hsp.1.trans hxc.symm)
    exact IrregQuot.mk_eq_iff.mpr (θ.trans (θ.symm hsp.2.2) (θ.trans hxx hxy))
  exact
    { θR := θ_R, θIR := θ_IR, compl_inv := irregSetoidOfCon_compl_iff θ
      cloud_sub := fun _ _ hab ↦ exists_mem_cloudUnion_regClassSet_iff.mpr (θ.sup hab hab)
      X := X, hX := hX, f := f
      hf_inj := fun c₁ c₂ h ↦ by
        have h₁ := c₁.2.choose_spec.choose_spec; have h₂ := c₂.2.choose_spec.choose_spec
        have hx₁x₂ : θ_R c₁.2.choose c₂.2.choose :=
          θ.trans h₁.2.2 (θ.trans (IrregQuot.mk_eq_iff.mp h) (θ.symm h₂.2.2))
        exact Subtype.ext (h₁.1.symm.trans ((QBCon.mkQuot_eq_iff.mpr hx₁x₂).trans h₂.1))
      hf_compl := fun c ↦ by
        have hsp := c.2.choose_spec.choose_spec
        have hxc' : θ_R.mkQuot c.2.chooseᶜ = c.1ᶜ := by rw [QBHomClass.map_compl, hsp.1]
        exact hf_unique _ c.2.chooseᶜ c.2.choose_spec.choose.compl hxc' (θ.compl hsp.2.2)
      hf_cloud := fun c ↦ by
        have hsp := c.2.choose_spec.choose_spec
        exact ⟨c.2.choose, c.2.choose_spec.choose, hsp.1, hsp.2.1, rfl⟩ }

theorem mem_X_decompDataOfCon_iff {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q)
    (c : (decompDataOfCon θ).θR.Quotient) :
    c ∈ (decompDataOfCon θ).X ↔ ∃ (x : RegularSubalgebra Q) (y : IrregularElem Q),
      (decompDataOfCon θ).θR.mkQuot x = c ∧ y.val ∈ cloud x.val ∧ θ x.val y.val :=
  ⟨fun ⟨x, h⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦ ⟨x, h⟩⟩

theorem decompDataOfCon_f_eq {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q)
    (c : (decompDataOfCon θ).X) (x : RegularSubalgebra Q) (y : IrregularElem Q)
    (hxc : (decompDataOfCon θ).θR.mkQuot x = c.1) (hxy : θ x.val y.val) :
    (decompDataOfCon θ).f c = IrregQuot.mk (decompDataOfCon θ).θIR y := by
  have hsp := c.2.choose_spec.choose_spec
  have hdef : (decompDataOfCon θ).f c =
      IrregQuot.mk (decompDataOfCon θ).θIR c.2.choose_spec.choose := rfl
  have hxx : θ c.2.choose.val x.val :=
    (QBCon.mkQuot_eq_iff (θ := (decompDataOfCon θ).θR)).mp (hsp.1.trans hxc.symm)
  exact hdef.trans (IrregQuot.mk_eq_iff.mpr (θ.trans (θ.symm hsp.2.2) (θ.trans hxx hxy)))

private lemma decompDataOfCon_cross_left_iff {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q)
    {a b : Q} (ha : IsRegular a) (hb : IsIrregular b) :
    (∃ hca : (decompDataOfCon θ).θR.mkQuot ⟨a, ha⟩ ∈ (decompDataOfCon θ).X,
      IrregQuot.mk (decompDataOfCon θ).θIR ⟨b, hb⟩ =
        (decompDataOfCon θ).f ⟨(decompDataOfCon θ).θR.mkQuot ⟨a, ha⟩, hca⟩) ↔ θ a b := by
  let D := decompDataOfCon θ
  refine ⟨fun ⟨hca, hbf⟩ ↦ ?_, fun hab ↦ ?_⟩
  · have hsp := hca.choose_spec.choose_spec
    have hax₀ : θ a hca.choose.val := (QBCon.mkQuot_eq_iff (θ := D.θR)).mp hsp.1.symm
    exact θ.trans hax₀ (θ.trans hsp.2.2 (θ.symm (IrregQuot.mk_eq_iff.mp hbf)))
  · have hab_sup : θ a (b ⊔ b) := ha.sup_eq_self ▸ θ.sup hab hab
    have hca : D.θR.mkQuot ⟨a, ha⟩ ∈ D.X :=
      ⟨toRegSup b, ⟨b, hb⟩, QBCon.mkQuot_eq_iff.mpr (θ.symm hab_sup),
        by rw [coe_toRegSup, mem_cloud_iff, sup_idem_of_sup], θ.trans (θ.symm hab_sup) hab⟩
    exact ⟨hca, (decompDataOfCon_f_eq θ ⟨D.θR.mkQuot ⟨a, ha⟩, hca⟩ ⟨a, ha⟩ ⟨b, hb⟩ rfl hab).symm⟩

/-- Synthesizing a congruence from `decompDataOfCon θ` recovers `θ` identically. -/
@[simp] theorem decompCon_decompDataOfCon {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q) :
    (decompDataOfCon θ).decompCon = θ := by
  ext a b; rw [CongruenceDecompData.decompCon_apply, CongruenceDecompData.decompRel_def]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | (⟨ha, hb, hca, hbf⟩ | ⟨ha, hb, hcb, haf⟩))
    · exact h
    · exact h
    · exact (decompDataOfCon_cross_left_iff θ ha hb).mp ⟨hca, hbf⟩
    · exact θ.symm ((decompDataOfCon_cross_left_iff θ hb ha).mp ⟨hcb, haf⟩)
  · by_cases ha : IsRegular a <;> by_cases hb : IsRegular b
    · exact Or.inl ⟨ha, hb, hab⟩
    · rcases (decompDataOfCon_cross_left_iff θ ha hb).mpr hab with ⟨hca, hbf⟩
      exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hca, hbf⟩))
    · rcases (decompDataOfCon_cross_left_iff θ hb ha).mpr (θ.symm hab) with ⟨hcb, haf⟩
      exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hcb, haf⟩))
    · exact Or.inr (Or.inl ⟨ha, hb, hab⟩)

theorem exists_congruenceDecompData {Q : Type*} [QuasiBooleanAlgebra Q] (θ : QBCon Q) :
    ∃ D : CongruenceDecompData Q, D.decompCon = θ :=
  ⟨decompDataOfCon θ, decompCon_decompDataOfCon θ⟩

theorem bijective_f_decompDataOfCon_chiCon {Q : Type*} [QuasiBooleanAlgebra Q] :
    Function.Bijective (decompDataOfCon (chiCon Q)).f := by
  let D := decompDataOfCon (chiCon Q)
  refine ⟨D.hf_inj, IrregQuot.ind fun y ↦ ?_⟩
  have hy_chi : chiCon Q (toRegSup y.val).val y.val :=
    chiCon_iff_sup_self.mpr (sup_idem_of_sup y.val y.val)
  have hc : D.θR.mkQuot (toRegSup y.val) ∈ D.X :=
    ⟨toRegSup y.val, y, rfl, by rw [coe_toRegSup, mem_cloud_iff, sup_idem_of_sup], hy_chi⟩
  exact ⟨⟨D.θR.mkQuot (toRegSup y.val), hc⟩,
    decompDataOfCon_f_eq (chiCon Q) ⟨D.θR.mkQuot (toRegSup y.val), hc⟩ (toRegSup y.val) y rfl
      hy_chi⟩

/-- Construct `FullCongruenceDecompData Q` recovering `chiCon Q` whenever every regular element's
cloud contains an irregular element. -/
@[expose] noncomputable def fullDecompDataOfEveryCloudHasIrregular
    {Q : Type*} [QuasiBooleanAlgebra Q]
    (hirreg : ∀ r : RegularSubalgebra Q, ∃ y : IrregularElem Q, y.val ∈ cloud r.val) :
    FullCongruenceDecompData Q :=
  let D := decompDataOfCon (chiCon Q)
  have hX_univ : ∀ c : D.θR.Quotient, c ∈ D.X := QBCon.Quotient.ind fun r ↦ by
    rcases hirreg r with ⟨y, hy⟩; exact ⟨r, y, rfl, hy, mem_cloud_iff_chiCon.mp hy⟩
  { θR := D.θR, θIR := D.θIR, compl_inv := D.compl_inv, cloud_sub := D.cloud_sub
    f := fun c ↦ D.f ⟨c, hX_univ c⟩, hf_inj := fun _ _ h ↦ congrArg Subtype.val (D.hf_inj h)
    hf_compl := fun c ↦ D.hf_compl ⟨c, hX_univ c⟩, hf_cloud := fun c ↦ D.hf_cloud ⟨c, hX_univ c⟩ }

@[simp] theorem fullDecompCon_fullDecompDataOfEveryCloudHasIrregular {Q : Type*}
    [QuasiBooleanAlgebra Q]
    (hirreg : ∀ r : RegularSubalgebra Q, ∃ y : IrregularElem Q, y.val ∈ cloud r.val) :
    (fullDecompDataOfEveryCloudHasIrregular hirreg).fullDecompCon = chiCon Q := by
  ext a b
  have hX_eq : (decompDataOfCon (chiCon Q)).X = Set.univ := Set.ext fun c ↦
    ⟨fun _ ↦ trivial, fun _ ↦ QBCon.Quotient.ind (fun r ↦ by
      rcases hirreg r with ⟨y, hy⟩; exact ⟨r, y, rfl, hy, mem_cloud_iff_chiCon.mp hy⟩) c⟩
  have hrel : (fullDecompDataOfEveryCloudHasIrregular hirreg).toCongruenceDecompData.decompRel a b ↔
      (decompDataOfCon (chiCon Q)).decompRel a b :=
    or_congr Iff.rfl (or_congr Iff.rfl (or_congr
      ⟨fun ⟨ha, hb, _, hbf⟩ ↦ ⟨ha, hb, hX_eq ▸ Set.mem_univ _, hbf⟩,
       fun ⟨ha, hb, _, hbf⟩ ↦ ⟨ha, hb, Set.mem_univ _, hbf⟩⟩
      ⟨fun ⟨ha, hb, _, haf⟩ ↦ ⟨ha, hb, hX_eq ▸ Set.mem_univ _, haf⟩,
       fun ⟨ha, hb, _, haf⟩ ↦ ⟨ha, hb, Set.mem_univ _, haf⟩⟩))
  rw [FullCongruenceDecompData.fullDecompCon_apply, hrel,
    ← CongruenceDecompData.decompCon_apply, decompCon_decompDataOfCon]

theorem isRegular_QB4_iff (r : QB4) : IsRegular r ↔ r = .zero ∨ r = .one := by
  rw [isRegular_iff]; cases r <;> decide
theorem isIrregular_QB4_iff (x : QB4) : IsIrregular x ↔ x = .a ∨ x = .b := by
  rw [isIrregular_iff, isRegular_iff]; cases x <;> decide
theorem isRegular_QB6_iff (r : QB6) : IsRegular r ↔ r = .zero ∨ r = .one := by
  rw [isRegular_iff]; cases r <;> decide
theorem isIrregular_QB6_iff (x : QB6) : IsIrregular x ↔ x = .a ∨ x = .e ∨ x = .f ∨ x = .b := by
  rw [isIrregular_iff, isRegular_iff]; cases x <;> decide

/-- Concrete instantiation of `FullCongruenceDecompData` on `QB4` recovering `chiCon QB4`. -/
@[expose] noncomputable def qb4ChiFullDecompData : FullCongruenceDecompData QB4 :=
  fullDecompDataOfEveryCloudHasIrregular fun ⟨r, hr⟩ ↦ by
    rcases (isRegular_QB4_iff r).mp hr with rfl | rfl
    · exact ⟨⟨.a, qb4_isIrregular_a⟩, mem_cloud_iff.mpr rfl⟩
    · exact ⟨⟨.b, qb4_isIrregular_b⟩, mem_cloud_iff.mpr rfl⟩

@[simp] theorem qb4ChiFullDecompData_fullDecompCon :
    qb4ChiFullDecompData.fullDecompCon = chiCon QB4 :=
  fullDecompCon_fullDecompDataOfEveryCloudHasIrregular _

/-- Concrete instantiation of `FullCongruenceDecompData` on `QB6` recovering `chiCon QB6`. -/
@[expose] noncomputable def qb6ChiFullDecompData : FullCongruenceDecompData QB6 :=
  fullDecompDataOfEveryCloudHasIrregular fun ⟨r, hr⟩ ↦ by
    rcases (isRegular_QB6_iff r).mp hr with rfl | rfl
    · exact ⟨⟨.a, qb6_isIrregular_a⟩, mem_cloud_iff.mpr rfl⟩
    · exact ⟨⟨.f, qb6_isIrregular_f⟩, mem_cloud_iff.mpr rfl⟩

@[simp] theorem qb6ChiFullDecompData_fullDecompCon :
    qb6ChiFullDecompData.fullDecompCon = chiCon QB6 :=
  fullDecompCon_fullDecompDataOfEveryCloudHasIrregular _

/-! ### 6. Concrete examples and remarks on $\mathbf{4}$, $\mathbf{F}_3$, and $\mathbf{6}$ -/

theorem example5_2_con_eq_tauCon :
    nonFlatPairCon QB4.not_isFlat ⊤ qb4_isIrregular_a qb4_a_mem_cloud_diff_regular =
      tauCon QB4 := by
  rw [nonFlatPairCon_eq_regularDiagExtCon_of_eq _ _ _ _ rfl, regularDiagExtCon_top]

theorem tauCon_QB4_iff_pairs (u v : QB4) :
    tauCon QB4 u v ↔ (u = .zero ∧ v = .zero) ∨ (u = .zero ∧ v = .one) ∨ (u = .one ∧ v = .zero) ∨
      (u = .one ∧ v = .one) ∨ (u = .a ∧ v = .a) ∨ (u = .b ∧ v = .b) := by
  rw [tauCon_iff, isRegular_iff, isRegular_iff]; cases u <;> cases v <;> decide

theorem decompDataOfCon_tauCon_QB4_parts (u v : QB4) :
    let D := decompDataOfCon (tauCon QB4)
    D.θR = ⊤ ∧
      (D.regRel u v ↔ (u = .zero ∧ v = .zero) ∨ (u = .zero ∧ v = .one) ∨
        (u = .one ∧ v = .zero) ∨ (u = .one ∧ v = .one)) ∧
      (D.irregRel u v ↔ (u = .a ∧ v = .a) ∨ (u = .b ∧ v = .b)) ∧ ¬ D.crossRel u v := by
  dsimp only; let D := decompDataOfCon (tauCon QB4)
  have hθR : D.θR = ⊤ := QBCon.ext fun rx ry ↦
    ⟨fun _ ↦ trivial, fun _ ↦ tauCon_iff.mpr (Or.inr ⟨rx.property, ry.property⟩)⟩
  have hX_empty : ∀ c : D.θR.Quotient, c ∉ D.X := fun _ ⟨x, y, _, _, hxy⟩ ↦
    (tauCon_iff.mp hxy).elim (fun heq ↦ y.property (heq ▸ x.property)) (fun h ↦ y.property h.2)
  have hreg : D.regRel u v ↔ IsRegular u ∧ IsRegular v :=
    ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, tauCon_iff.mpr (Or.inr ⟨hu, hv⟩)⟩⟩
  have hirreg : D.irregRel u v ↔ IsIrregular u ∧ u = v :=
    ⟨fun ⟨hu, _, huv⟩ ↦ ⟨hu, (tauCon_iff.mp huv).resolve_right fun h ↦ hu h.1⟩,
     fun ⟨hu, heq⟩ ↦ heq ▸ ⟨hu, hu, (tauCon QB4).refl u⟩⟩
  refine ⟨hθR, ?_, ?_, fun | Or.inl ⟨_, _, hc, _⟩ | Or.inr ⟨_, _, hc, _⟩ => hX_empty _ hc⟩
  · rw [hreg, isRegular_iff, isRegular_iff]; cases u <;> cases v <;> decide
  · rw [hirreg, isIrregular_iff, isRegular_iff]; cases u <;> cases v <;> decide

theorem decompDataOfCon_tauCon_QB4_X_eq_empty :
    (decompDataOfCon (tauCon QB4)).X = ∅ ∧ (decompDataOfCon (tauCon QB4)).X ≠ Set.univ := by
  have hempty : (decompDataOfCon (tauCon QB4)).X = ∅ := Set.eq_empty_of_forall_notMem
    fun _ ⟨x, y, _, _, hxy⟩ ↦
      (tauCon_iff.mp hxy).elim (fun heq ↦ y.property (heq ▸ x.property)) (fun h ↦ y.property h.2)
  refine ⟨hempty, fun huniv ↦ ?_⟩
  have hmem : (decompDataOfCon (tauCon QB4)).θR.mkQuot ⊥ ∈ (decompDataOfCon (tauCon QB4)).X :=
    huniv ▸ Set.mem_univ _
  rw [hempty] at hmem; exact hmem

/-- Equivalence between `IrregQuot (decompDataOfCon (tauCon QB4)).θIR` (`{{a}, {b}}`) and
`Bool`. -/
@[expose] noncomputable def irregQuotTauQB4EquivBool :
    IrregQuot (decompDataOfCon (tauCon QB4)).θIR ≃ Bool where
  toFun := _root_.Quotient.lift (fun x : IrregularElem QB4 ↦ decide (x.val = .b)) fun x y h ↦
    (tauCon_iff.mp h).elim (fun heq ↦ by rw [heq]) (fun hx ↦ False.elim (x.property hx.1))
  invFun b := cond b (IrregQuot.mk _ ⟨.b, qb4_isIrregular_b⟩)
    (IrregQuot.mk _ ⟨.a, qb4_isIrregular_a⟩)
  left_inv := IrregQuot.ind fun ⟨x, hx⟩ ↦ by
    rcases (isIrregular_QB4_iff x).mp hx with rfl | rfl <;> rfl
  right_inv b := by cases b <;> rfl

/-- In the decomposition of `tauCon QB4`, `IrregQuot θIR` has size `2` and `f` is injective but not
surjective. -/
theorem example5_2_remark5_4_f_injective_not_surjective :
    let D := decompDataOfCon (tauCon QB4)
    Nat.card (IrregQuot D.θIR) = 2 ∧ Function.Injective D.f ∧ ¬ Function.Surjective D.f := by
  dsimp only; let D := decompDataOfCon (tauCon QB4)
  refine ⟨by rw [Nat.card_congr irregQuotTauQB4EquivBool]; simp, D.hf_inj, fun hsurj ↦ ?_⟩
  rcases hsurj (IrregQuot.mk D.θIR ⟨.a, qb4_isIrregular_a⟩) with ⟨c, _⟩
  exact (decompDataOfCon_tauCon_QB4_X_eq_empty.1 ▸ c.2 : c.1 ∈ (∅ : Set D.θR.Quotient))

theorem f3_c_d_properties :
    F3.c ≠ F3.d ∧ (F3.c)ᶜ ≠ F3.c ∧ (F3.d)ᶜ ≠ F3.d ∧ IsIrregular F3.c ∧ IsIrregular F3.d := by
  simp only [isIrregular_iff, isRegular_iff]; decide

/-- Explicit 5-pair characterization of `flatPairCon F3.isFlat_F3 F3.c F3.d`. -/
theorem flatPairCon_F3_c_d_iff_pairs (u v : F3) :
    flatPairCon F3.isFlat_F3 .c .d u v ↔ (u = .zero ∧ v = .zero) ∨ (u = .c ∧ v = .c) ∨
      (u = .d ∧ v = .d) ∨ (u = .c ∧ v = .d) ∨ (u = .d ∧ v = .c) := by
  rw [flatPairCon_apply, flatPairRel_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases u <;> cases v <;> decide

theorem flatPairCon_F3_c_d_eq_flatDecompCon_top :
    flatPairCon F3.isFlat_F3 .c .d = flatDecompCon F3.isFlat_F3 ⊤ (fun _ _ ↦ Iff.rfl) := by
  ext u v; rw [flatPairCon_F3_c_d_iff_pairs, flatDecompCon_apply]
  have htop (a b : IrregularElem F3) : (⊤ : Setoid (IrregularElem F3)).r a b ↔ True := Iff.rfl
  simp only [htop, exists_prop, and_true, isIrregular_iff, isRegular_iff]
  cases u <;> cases v <;> decide

/-- The literal 20-pair relation on `QB6` written in the final example of Section 5. -/
@[expose] def example54LiteralRel (u v : QB6) : Prop :=
  (u = .zero ∧ v = .zero) ∨ (u = .zero ∧ v = .one) ∨ (u = .one ∧ v = .zero) ∨
    (u = .one ∧ v = .one) ∨ (u = .a ∧ v = .a) ∨ (u = .e ∧ v = .e) ∨ (u = .f ∧ v = .f) ∨
    (u = .b ∧ v = .b) ∨ (u = .zero ∧ v = .a) ∨ (u = .zero ∧ v = .e) ∨ (u = .a ∧ v = .zero) ∨
    (u = .e ∧ v = .zero) ∨ (u = .a ∧ v = .e) ∨ (u = .e ∧ v = .a) ∨ (u = .one ∧ v = .f) ∨
    (u = .one ∧ v = .b) ∨ (u = .f ∧ v = .one) ∨ (u = .b ∧ v = .one) ∨ (u = .f ∧ v = .b) ∨
    (u = .b ∧ v = .f)

theorem example5_4_literalRel_def (u v : QB6) :
    example54LiteralRel u v =
      ((u = .zero ∧ v = .zero) ∨ (u = .zero ∧ v = .one) ∨ (u = .one ∧ v = .zero) ∨
        (u = .one ∧ v = .one) ∨ (u = .a ∧ v = .a) ∨ (u = .e ∧ v = .e) ∨ (u = .f ∧ v = .f) ∨
        (u = .b ∧ v = .b) ∨ (u = .zero ∧ v = .a) ∨ (u = .zero ∧ v = .e) ∨ (u = .a ∧ v = .zero) ∨
        (u = .e ∧ v = .zero) ∨ (u = .a ∧ v = .e) ∨ (u = .e ∧ v = .a) ∨ (u = .one ∧ v = .f) ∨
        (u = .one ∧ v = .b) ∨ (u = .f ∧ v = .one) ∨ (u = .b ∧ v = .one) ∨ (u = .f ∧ v = .b) ∨
        (u = .b ∧ v = .f)) := rfl

/-- `example54LiteralRel` is not transitive and hence not an equivalence relation on `QB6`. -/
theorem example5_4_literalRel_not_equivalence :
    example54LiteralRel .a .zero ∧ example54LiteralRel .zero .one ∧
      ¬ example54LiteralRel .a .one ∧ ¬ Equivalence example54LiteralRel := by
  have ha0 : example54LiteralRel .a .zero := by rw [example5_4_literalRel_def]; decide
  have h01 : example54LiteralRel .zero .one := by rw [example5_4_literalRel_def]; decide
  have hnot_a1 : ¬ example54LiteralRel .a .one := by rw [example5_4_literalRel_def]; decide
  exact ⟨ha0, h01, hnot_a1, fun heqv ↦ hnot_a1 (heqv.trans ha0 h01)⟩

/-- Removing `(0, 1)` and `(1, 0)` from `example54LiteralRel` yields `chiCon QB6`. -/
theorem chiCon_QB6_iff_repaired_pairs (u v : QB6) :
    chiCon QB6 u v ↔
      example54LiteralRel u v ∧ ¬ (u = .zero ∧ v = .one) ∧ ¬ (u = .one ∧ v = .zero) := by
  rw [chiCon_iff_sup_self, example5_4_literalRel_def]; cases u <;> cases v <;> decide

theorem decompDataOfCon_chiCon_QB6_parts (u v : QB6) :
    let D := decompDataOfCon (chiCon QB6)
    D.θR = ⊥ ∧ (D.regRel u v ↔ (u = .zero ∧ v = .zero) ∨ (u = .one ∧ v = .one)) ∧
      (D.irregRel u v ↔
        (u = .a ∧ v = .a) ∨ (u = .e ∧ v = .e) ∨ (u = .f ∧ v = .f) ∨ (u = .b ∧ v = .b) ∨
          (u = .a ∧ v = .e) ∨ (u = .e ∧ v = .a) ∨ (u = .f ∧ v = .b) ∨ (u = .b ∧ v = .f)) ∧
      (D.crossRel u v ↔
        (u = .zero ∧ v = .a) ∨ (u = .zero ∧ v = .e) ∨ (u = .a ∧ v = .zero) ∨
          (u = .e ∧ v = .zero) ∨ (u = .one ∧ v = .f) ∨ (u = .one ∧ v = .b) ∨
          (u = .f ∧ v = .one) ∨ (u = .b ∧ v = .one)) := by
  dsimp only; let D := decompDataOfCon (chiCon QB6)
  have hθR : D.θR = ⊥ := by
    ext rx ry; change chiCon QB6 rx.val ry.val ↔ rx = ry
    rw [chiCon_iff_sup_self, rx.property.sup_eq_self, ry.property.sup_eq_self,
      RegularSubalgebra.coe_inj]
  have hdecomp : D.decompRel u v ↔ chiCon QB6 u v := by
    rw [← CongruenceDecompData.decompCon_apply, decompCon_decompDataOfCon]
  have hreg : D.regRel u v ↔ IsRegular u ∧ u = v :=
    ⟨fun ⟨hu, hv, huv⟩ ↦
      ⟨hu, hu.sup_eq_self.symm.trans ((chiCon_iff_sup_self.mp huv).trans hv.sup_eq_self)⟩,
     fun ⟨hu, heq⟩ ↦ heq ▸ ⟨hu, hu, (chiCon QB6).refl u⟩⟩
  have hirreg : D.irregRel u v ↔ IsIrregular u ∧ IsIrregular v ∧ u ⊔ u = v ⊔ v :=
    ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, chiCon_iff_sup_self.mp huv⟩,
     fun ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, chiCon_iff_sup_self.mpr huv⟩⟩
  have hcross : D.crossRel u v ↔
      u ⊔ u = v ⊔ v ∧ ¬ (IsRegular u ∧ IsRegular v) ∧ ¬ (IsIrregular u ∧ IsIrregular v) := by
    rw [← chiCon_iff_sup_self, ← hdecomp, CongruenceDecompData.decompRel_def]
    refine ⟨fun hc ↦ ⟨Or.inr (Or.inr hc), ?_, ?_⟩, ?_⟩
    · exact fun ⟨hu, hv⟩ ↦ hc.elim (fun h ↦ h.2.1 hv) (fun h ↦ h.1 hu)
    · exact fun ⟨hu, hv⟩ ↦ hc.elim (fun h ↦ hu h.1) (fun h ↦ hv h.2.1)
    · rintro ⟨⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ | hc, hnr, hni⟩
      · exact False.elim (hnr ⟨hu, hv⟩)
      · exact False.elim (hni ⟨hu, hv⟩)
      · exact hc
  refine ⟨hθR, ?_, ?_, ?_⟩
  · rw [hreg, isRegular_iff]; cases u <;> cases v <;> decide
  · rw [hirreg, isIrregular_iff, isIrregular_iff, isRegular_iff, isRegular_iff]
    cases u <;> cases v <;> decide
  · rw [hcross, isIrregular_iff, isIrregular_iff, isRegular_iff, isRegular_iff]
    cases u <;> cases v <;> decide

theorem decompDataOfCon_chiCon_QB6_X_eq_univ :
    (decompDataOfCon (chiCon QB6)).X = Set.univ := by
  ext c; simp only [Set.mem_univ, iff_true]
  refine QBCon.Quotient.ind (fun ⟨r, hr⟩ ↦ ?_) c
  rcases (isRegular_QB6_iff r).mp hr with rfl | rfl
  · exact ⟨⟨.zero, isRegular_bot⟩, ⟨.a, qb6_isIrregular_a⟩, rfl,
      mem_cloud_iff.mpr rfl, chiCon_iff_sup_self.mpr rfl⟩
  · exact ⟨⟨.one, isRegular_top⟩, ⟨.f, qb6_isIrregular_f⟩, rfl,
      mem_cloud_iff.mpr rfl, chiCon_iff_sup_self.mpr rfl⟩

/-- Equivalence between `IrregQuot (decompDataOfCon (chiCon QB6)).θIR` and `Bool`. -/
@[expose] noncomputable def irregQuotChiQB6EquivBool :
    IrregQuot (decompDataOfCon (chiCon QB6)).θIR ≃ Bool where
  toFun := _root_.Quotient.lift
    (fun x : IrregularElem QB6 ↦ decide (x.val ⊔ x.val = .one)) fun _ _ h ↦ by
      rw [chiCon_iff_sup_self.mp h]
  invFun b := cond b (IrregQuot.mk _ ⟨.f, qb6_isIrregular_f⟩)
    (IrregQuot.mk _ ⟨.a, qb6_isIrregular_a⟩)
  left_inv := IrregQuot.ind fun ⟨x, hx⟩ ↦ by
    rcases (isIrregular_QB6_iff x).mp hx with rfl | rfl | rfl | rfl <;>
      exact IrregQuot.mk_eq_iff.mpr (chiCon_iff_sup_self.mpr rfl)
  right_inv b := by cases b <;> rfl

/-- Equivalence between `(decompDataOfCon (chiCon QB6)).θR.Quotient` and `Bool`. -/
@[expose] noncomputable def regQuotChiQB6EquivBool :
    (decompDataOfCon (chiCon QB6)).θR.Quotient ≃ Bool where
  toFun := _root_.Quotient.lift
    (fun r : RegularSubalgebra QB6 ↦ decide (r.val = .one)) fun r₁ r₂ h ↦ by
      rw [r₁.property.sup_eq_self.symm.trans
        ((chiCon_iff_sup_self.mp h).trans r₂.property.sup_eq_self)]
  invFun b := cond b ((decompDataOfCon (chiCon QB6)).θR.mkQuot ⊤)
    ((decompDataOfCon (chiCon QB6)).θR.mkQuot ⊥)
  left_inv := QBCon.Quotient.ind fun ⟨r, hr⟩ ↦ by
    rcases (isRegular_QB6_iff r).mp hr with rfl | rfl <;> rfl
  right_inv b := by cases b <;> rfl

/-- In the repaired six-element example (`chiCon QB6`), `X = Set.univ` and `IrregQuot θIR` both
have size `2`, and `f` is bijective. -/
theorem remark5_5_bijective_f :
    let D := decompDataOfCon (chiCon QB6)
    D.X = Set.univ ∧ Nat.card D.X = 2 ∧ Nat.card (IrregQuot D.θIR) = 2 ∧
      Function.Bijective D.f := by
  dsimp only; let D := decompDataOfCon (chiCon QB6)
  have hX : D.X = Set.univ := decompDataOfCon_chiCon_QB6_X_eq_univ
  let eqvX : D.X ≃ D.θR.Quotient :=
    ⟨Subtype.val, fun q ↦ ⟨q, hX.symm ▸ Set.mem_univ q⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨hX, by rw [Nat.card_congr (eqvX.trans regQuotChiQB6EquivBool)]; simp,
    by rw [Nat.card_congr irregQuotChiQB6EquivBool]; simp, bijective_f_decompDataOfCon_chiCon⟩

end Papers.arxiv_2510_23094
