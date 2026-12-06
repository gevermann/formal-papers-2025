module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Papers.arxiv_2510_14568.GardenOfEden

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansivity and Transitivity on Products of Non-Abelian Simple Groups

Formalizes Definition 5 (`IsMinimalWrt`, `main.tex:1056`), the coordinate-permutation-shift-
automorphism representation of injective GCAs on `Fin m → S` (`[nostro, Lemma 11]`, proved
unconditionally), Equation `(Delta)` (`main.tex:1085`), and **Theorem 5** (`simpleiso`,
`main.tex:1067-1092`) from *Decidability and Characterization of Expansivity for Group Cellular
Automata* (`arXiv:2510.14568`).

## Main definitions

- `GCA.IsMinimalWrt` (**Definition 5**, `main.tex:1056`): `Fin m → S` is minimal with respect to `F`
  if no complementary nonempty partition `I ⊔ J = Fin m` has both coordinate factors preserved
  by `F`.
- `cycleShift`: the sum `Δ(C)` of coordinate shift offsets around the cycle of a coordinate `t`
  (`main.tex:1085`).

## Main results

- `simpleProd_gca_structure`: every injective GCA on `Fin m → S` (`S` finite non-abelian simple)
  has the form `F c z t = θ t (c (z + shift t) (r t))` for a permutation `r`, shifts `shift`, and
  automorphisms `θ`.
- `isMinimalWrt_iff_single_cycle`: `Fin m → S` is minimal with respect to `F` iff `r` is a single
  cycle.
- `exists_pow_eq_pure_shift` (**Equation `(Delta)`**, `main.tex:1085`): some positive iterate
  `F^[K]` acts coordinatewise as a pure shift by a positive multiple of `cycleShift r shift t`.
- `isTopologicallyTransitive_iff_isExpansive_of_nonabelian_simple_prod` (**Theorem 5**,
  `simpleiso`, `main.tex:1067`): for any injective GCA `F` on `Fin m → S`, topological
  transitivity, topological mixing, expansivity, and `∀ t, cycleShift r shift t ≠ 0` are equivalent.
-/

public section

namespace Papers.arxiv_2510_14568

/-! ### Coordinate subgroups and normal subgroups of `Fin m → S` -/

/-- Coordinate inclusion `ι_r : S →* (Fin m → S)`. -/
def coordInclSimple {S : Type*} [Group S] {m : ℕ} (r : Fin m) : S →* (Fin m → S) where
  toFun s t := if t = r then s else 1
  map_one' := by ext t; split_ifs <;> rfl
  map_mul' a b := by
    ext t
    change (if t = r then a * b else 1) = (if t = r then a else 1) * (if t = r then b else 1)
    split_ifs <;> simp

theorem coordInclSimple_apply {S : Type*} [Group S] {m : ℕ} (r : Fin m) (s : S) (t : Fin m) :
    coordInclSimple r s t = if t = r then s else 1 := by
  rfl

/-- Coordinate projection `π_t : (Fin m → S) →* S`. -/
def coordProjSimple {S : Type*} [Group S] {m : ℕ} (t : Fin m) : (Fin m → S) →* S where
  toFun g := g t
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordProjSimple_apply {S : Type*} [Group S] {m : ℕ} (t : Fin m) (g : Fin m → S) :
    coordProjSimple t g = g t := by
  rfl

/-- Coordinate product subgroup `S^I = { g : Fin m → S | ∀ t ∉ I, g t = 1 }`. -/
def coordSubgroup {S : Type*} [Group S] {m : ℕ} (I : Finset (Fin m)) : Subgroup (Fin m → S) where
  carrier := { g : Fin m → S | ∀ t : Fin m, t ∉ I → g t = 1 }
  one_mem' _ _ := rfl
  mul_mem' ha hb t ht := by simp [ha t ht, hb t ht]
  inv_mem' ha t ht := by simp [ha t ht]

theorem mem_coordSubgroup {S : Type*} [Group S] {m : ℕ} {I : Finset (Fin m)} {g : Fin m → S} :
    g ∈ coordSubgroup I ↔ ∀ t : Fin m, t ∉ I → g t = 1 := by
  rfl

theorem coordSubgroup_normal {S : Type*} [Group S] {m : ℕ} (I : Finset (Fin m)) :
    (coordSubgroup (S := S) I).Normal where
  conj_mem n hn g t ht := by simp [hn t ht]

section NonAbelianSimpleProd

variable {S : Type*} [Group S] [Finite S]

omit [Finite S] in
private theorem center_eq_bot_of_nonabelian (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a) :
    Subgroup.center S = ⊥ := by
  let _ : IsSimpleGroup S := hsimple
  have hnorm : (Subgroup.center S).Normal :=
    ⟨fun n hn g ↦ Subgroup.mem_center_iff.mpr fun y ↦ by
      rw [Subgroup.mem_center_iff.mp hn g, mul_inv_cancel_right]
      exact Subgroup.mem_center_iff.mp hn y⟩
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · exact hbot
  · exfalso
    apply hnonab
    intro a b
    have hb : b ∈ Subgroup.center S := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp hb) a

omit [Finite S] in
/-- Every normal subgroup of `Fin m → S` (`S` non-abelian simple) is a coordinate product
subgroup `coordSubgroup I`. -/
theorem normal_subgroup_eq_coordSubgroup {m : ℕ} (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (N : Subgroup (Fin m → S)) [N.Normal] :
    ∃ I : Finset (Fin m), N = coordSubgroup I := by
  classical
  let _ : IsSimpleGroup S := hsimple
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ∃ g ∈ N, g i ≠ 1
  refine ⟨I, le_antisymm ?_ ?_⟩
  · intro g hg t ht
    by_contra hne
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨g, hg, hne⟩⟩)
  · have hincl_mem : ∀ i ∈ I, ∀ s : S, coordInclSimple i s ∈ N := by
      intro i hi
      obtain ⟨g, hgN, hgi⟩ := (Finset.mem_filter.mp hi).2
      have hnot_center : g i ∉ Subgroup.center S := by
        rw [center_eq_bot_of_nonabelian hsimple hnonab, Subgroup.mem_bot]
        exact hgi
      have hex_comm : ∃ s₀ : S, g i * s₀ * (g i)⁻¹ * s₀⁻¹ ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hnot_center
        rw [Subgroup.mem_center_iff]
        intro s₀
        have h1 := hall s₀
        have h2 : g i * s₀ = s₀ * g i := by
          have hmul := congrArg (· * (s₀ * g i)) h1
          simpa [mul_assoc] using hmul
        exact h2.symm
      obtain ⟨s₀, hs₀⟩ := hex_comm
      let comm : Fin m → S :=
        g * coordInclSimple i s₀ * g⁻¹ * (coordInclSimple i s₀)⁻¹
      have hcomm_mem : comm ∈ N := by
        have h1 : coordInclSimple i s₀ * g⁻¹ * (coordInclSimple i s₀)⁻¹ ∈ N :=
          (‹N.Normal›).conj_mem g⁻¹ (N.inv_mem hgN) (coordInclSimple i s₀)
        have h2 : g * (coordInclSimple i s₀ * g⁻¹ * (coordInclSimple i s₀)⁻¹) ∈ N :=
          N.mul_mem hgN h1
        simpa [comm, mul_assoc] using h2
      have hcomm_eq : comm = coordInclSimple i (g i * s₀ * (g i)⁻¹ * s₀⁻¹) := by
        ext t
        by_cases hti : t = i
        · subst hti; simp [comm, coordInclSimple]
        · simp [comm, coordInclSimple, hti]
      let K : Subgroup S := N.comap (coordInclSimple i)
      have hK_norm : K.Normal := ‹N.Normal›.comap (coordInclSimple i)
      have hK_ne_bot : K ≠ ⊥ := by
        intro hbot
        have hmem : g i * s₀ * (g i)⁻¹ * s₀⁻¹ ∈ K := by
          change coordInclSimple i (g i * s₀ * (g i)⁻¹ * s₀⁻¹) ∈ N
          rwa [← hcomm_eq]
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hs₀ hmem
      have hK_top : K = ⊤ := hK_norm.eq_bot_or_eq_top.resolve_left hK_ne_bot
      intro s
      have hs : s ∈ K := by rw [hK_top]; trivial
      exact hs
    intro g hg
    have hg_eq : g = ((List.finRange m).map fun i ↦ coordInclSimple i (g i)).prod := by
      ext t
      have hprod : ∀ (l : List (Fin m)), l.Nodup →
          ((l.map fun i ↦ coordInclSimple i (g i)).prod) t = if t ∈ l then g t else 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2]
          by_cases hta : t = a
          · subst hta
            simp [coordInclSimple, hnd.1]
          · simp [coordInclSimple, hta]
      rw [hprod (List.finRange m) (List.nodup_finRange m)]
      simp [List.mem_finRange]
    rw [hg_eq]
    refine N.list_prod_mem fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    by_cases hi : i ∈ I
    · exact hincl_mem i hi (g i)
    · rw [hg i hi, map_one]; exact N.one_mem

/-- Two commuting endomorphisms of a finite non-abelian simple group cannot both be nontrivial. -/
private theorem eq_one_or_eq_one_of_commute (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (φ₁ φ₂ : S →* S) (hcomm : ∀ a b : S, φ₁ a * φ₂ b = φ₂ b * φ₁ a) :
    φ₁ = 1 ∨ φ₂ = 1 := by
  classical
  let _ : IsSimpleGroup S := hsimple
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  have hsurj : ∀ φ : S →* S, φ ≠ 1 → Function.Surjective φ := by
    intro φ hne
    have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦ hne (by
      ext s; exact (MonoidHom.mem_ker.mp (by rw [htop]; trivial)))
    have hker_bot : φ.ker = ⊥ := φ.normal_ker.eq_bot_or_eq_top.resolve_right hker_ne_top
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    exact Finite.surjective_of_injective hinj
  have hs1 := hsurj φ₁ h1
  have hs2 := hsurj φ₂ h2
  apply hnonab
  intro x y
  obtain ⟨a, rfl⟩ := hs1 x
  obtain ⟨b, rfl⟩ := hs2 y
  exact hcomm a b

/-- **Structure of Injective GCAs on `Fin m → S`** (`[nostro, Lemma 11]`, proved unconditionally):
every injective GCA `F` on `Fin m → S` (`S` finite non-abelian simple) acts coordinatewise by a
permutation `r : Equiv.Perm (Fin m)`, shifts `shift : Fin m → ℤ`, and automorphisms
`θ : Fin m → MulAut S`: `F c z t = θ t (c (z + shift t) (r t))`. -/
theorem simpleProd_gca_structure {m : ℕ} (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (F : GCA (Fin m → S)) (hinj : Function.Injective F) :
    ∃ (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (θ : Fin m → MulAut S),
      ∀ (c : ℤ → Fin m → S) (z : ℤ) (t : Fin m),
        F c z t = θ t (c (z + shift t) (r t)) := by
  classical
  let _ : IsSimpleGroup S := hsimple
  obtain ⟨ρ, L, rfl⟩ := F.exists_localGCA
  let α : Fin (2 * ρ + 1) → Fin m → Fin m → (S →* S) := fun k r t ↦
    (coordProjSimple t).comp ((L.compHom k).comp (coordInclSimple r))
  have hα_comm : ∀ (t : Fin m) (k₁ k₂ : Fin (2 * ρ + 1)) (r₁ r₂ : Fin m),
      (k₁, r₁) ≠ (k₂, r₂) → ∀ a b : S, α k₁ r₁ t a * α k₂ r₂ t b = α k₂ r₂ t b * α k₁ r₁ t a := by
    intro t k₁ k₂ r₁ r₂ hne a b
    by_cases hk : k₁ = k₂
    · subst hk
      have hr : r₁ ≠ r₂ := fun h ↦ hne (Prod.ext rfl h)
      have hcomm_in : coordInclSimple r₁ a * coordInclSimple r₂ b =
          coordInclSimple r₂ b * coordInclSimple r₁ a := by
        ext j
        by_cases hj1 : j = r₁
        · subst hj1; simp [coordInclSimple, hr]
        · simp [coordInclSimple, hj1]
      have hcomm_out := congrArg (L.compHom k₁) hcomm_in
      rw [map_mul, map_mul] at hcomm_out
      exact congrFun hcomm_out t
    · have hcomm_out := L.commute_compHom hk (coordInclSimple r₁ a) (coordInclSimple r₂ b)
      exact congrFun hcomm_out t
  have hα_uniq : ∀ (t : Fin m) (p₁ p₂ : Fin (2 * ρ + 1) × Fin m),
      α p₁.1 p₁.2 t ≠ 1 → α p₂.1 p₂.2 t ≠ 1 → p₁ = p₂ := by
    intro t p₁ p₂ h1 h2
    by_contra hne
    rcases eq_one_or_eq_one_of_commute hsimple hnonab _ _
        (hα_comm t p₁.1 p₂.1 p₁.2 p₂.2 hne) with h | h
    · exact h1 h
    · exact h2 h
  have hcomp_prod : ∀ (k : Fin (2 * ρ + 1)) (g : Fin m → S),
      L.compHom k g =
        ((List.finRange m).map fun r ↦ L.compHom k (coordInclSimple r (g r))).prod := by
    intro k g
    have hg_eq : g = ((List.finRange m).map fun r ↦ coordInclSimple r (g r)).prod := by
      ext j
      have hprod : ∀ (l : List (Fin m)), l.Nodup →
          ((l.map fun r ↦ coordInclSimple r (g r)).prod) j = if j ∈ l then g j else 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2]
          by_cases hja : j = a
          · subst hja; simp [coordInclSimple, hnd.1]
          · simp [coordInclSimple, hja]
      rw [hprod (List.finRange m) (List.nodup_finRange m)]
      simp [List.mem_finRange]
    conv_lhs => rw [hg_eq]
    rw [map_list_prod, List.map_map]
    rfl
  have hsurj := L.toGCA.surjective_of_injective hinj
  have hα_exists : ∀ t : Fin m, ∃ p : Fin (2 * ρ + 1) × Fin m, α p.1 p.2 t ≠ 1 := by
    intro t
    by_contra hno
    push Not at hno
    obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
    obtain ⟨c, hc⟩ := hsurj (fun _ _ ↦ s₀)
    have h0 : L.toGCA c 0 t = s₀ := congrFun (congrFun hc 0) t
    have hval1 : L.toGCA c 0 t = 1 := by
      rw [LocalGCA.toGCA_apply, L.localRule_eq_prod_compHom]
      have hlist1 : ∀ l : List (Fin (2 * ρ + 1)),
          ((l.map fun k ↦ L.compHom k (LocalGCA.window ρ c 0 k)).prod) t = 1 := by
        intro l
        induction l with
        | nil => rfl
        | cons k l ih =>
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, mul_one, hcomp_prod]
          have hinner : ∀ l' : List (Fin m),
              ((l'.map fun r ↦
                L.compHom k (coordInclSimple r (LocalGCA.window ρ c 0 k r))).prod) t = 1 := by
            intro l'
            induction l' with
            | nil => rfl
            | cons r l' ihr =>
              rw [List.map_cons, List.prod_cons, Pi.mul_apply, ihr, mul_one]
              change α k r t (LocalGCA.window ρ c 0 k r) = 1
              rw [hno (k, r)]; rfl
          exact hinner (List.finRange m)
      exact hlist1 (List.finRange (2 * ρ + 1))
    exact hs₀ (h0.symm.trans hval1)
  choose pOf hpOf using hα_exists
  let kOf : Fin m → Fin (2 * ρ + 1) := fun t ↦ (pOf t).1
  let rOf : Fin m → Fin m := fun t ↦ (pOf t).2
  have hformula : ∀ (c : ℤ → Fin m → S) (z : ℤ) (t : Fin m),
      L.toGCA c z t = α (kOf t) (rOf t) t (c (z + ((kOf t : ℤ) - (ρ : ℤ))) (rOf t)) := by
    intro c z t
    rw [LocalGCA.toGCA_apply, L.localRule_eq_prod_compHom]
    have houter : ∀ l : List (Fin (2 * ρ + 1)), l.Nodup →
        ((l.map fun k ↦ L.compHom k (LocalGCA.window ρ c z k)).prod) t =
        if kOf t ∈ l then α (kOf t) (rOf t) t (LocalGCA.window ρ c z (kOf t) (rOf t)) else 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons k l ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2]
        have hinner : ∀ l' : List (Fin m), l'.Nodup →
            ((l'.map fun r ↦
              L.compHom k (coordInclSimple r (LocalGCA.window ρ c z k r))).prod) t =
            if k = kOf t ∧ rOf t ∈ l' then
              α (kOf t) (rOf t) t (LocalGCA.window ρ c z (kOf t) (rOf t))
            else 1 := by
          intro l' hnd'
          induction l' with
          | nil => simp
          | cons r l' ihr =>
            rw [List.nodup_cons] at hnd'
            rw [List.map_cons, List.prod_cons, Pi.mul_apply, ihr hnd'.2]
            by_cases hkr : (k, r) = pOf t
            · have hk_eq : k = kOf t := congrArg Prod.fst hkr
              have hr_eq : r = rOf t := congrArg Prod.snd hkr
              subst hk_eq; subst hr_eq
              have hnot : rOf t ∉ l' := hnd'.1
              simp only [List.mem_cons, true_or, and_self, ↓reduceIte, hnot, and_false, mul_one]
              rfl
            · have hα1 : α k r t = 1 := by
                by_contra hne
                exact hkr (hα_uniq t (k, r) (pOf t) hne (hpOf t))
              have hval : L.compHom k (coordInclSimple r (LocalGCA.window ρ c z k r)) t = 1 := by
                change α k r t (LocalGCA.window ρ c z k r) = 1
                rw [hα1]; rfl
              rw [hval, one_mul]
              by_cases hcond : k = kOf t ∧ rOf t = r
              · exact absurd (Prod.ext hcond.1 hcond.2.symm) hkr
              · simp only [List.mem_cons]
                by_cases hk : k = kOf t
                · have hne_r : rOf t ≠ r := fun h ↦ hcond ⟨hk, h⟩
                  simp [hk, hne_r]
                · simp [hk]
        rw [hcomp_prod, hinner (List.finRange m) (List.nodup_finRange m)]
        by_cases hk : k = kOf t
        · subst hk
          simp [List.mem_finRange, hnd.1]
        · have hne : kOf t ≠ k := Ne.symm hk
          simp [hk, hne]
    rw [houter (List.finRange (2 * ρ + 1)) (List.nodup_finRange _)]
    simp [List.mem_finRange, LocalGCA.window_apply]
  have hα_bij : ∀ t : Fin m, Function.Bijective (α (kOf t) (rOf t) t) := fun t ↦ by
    have hker_ne : (α (kOf t) (rOf t) t).ker ≠ ⊤ := fun htop ↦ hpOf t (by
      ext s; exact MonoidHom.mem_ker.mp (by rw [htop]; trivial))
    have hker_bot : (α (kOf t) (rOf t) t).ker = ⊥ :=
      (α (kOf t) (rOf t) t).normal_ker.eq_bot_or_eq_top.resolve_right hker_ne
    have hinj_α : Function.Injective (α (kOf t) (rOf t) t) :=
      (MonoidHom.ker_eq_bot_iff _).mp hker_bot
    exact ⟨hinj_α, Finite.surjective_of_injective hinj_α⟩
  have hr_surj : Function.Surjective rOf := by
    intro r₀
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
    let c : ℤ → Fin m → S := fun z r ↦ if z = 0 ∧ r = r₀ then s₀ else 1
    have hc_eq : L.toGCA c = L.toGCA 1 := by
      ext z t
      rw [hformula c z t, hformula 1 z t]
      have hne : rOf t ≠ r₀ := hnot t
      simp [c, hne]
    have hc1 := hinj hc_eq
    have h0 := congrFun (congrFun hc1 0) r₀
    simp only [c, and_self, ↓reduceIte, Pi.one_apply] at h0
    exact hs₀ h0
  have hr_bij : Function.Bijective rOf := ⟨Finite.injective_iff_surjective.mpr hr_surj, hr_surj⟩
  refine ⟨Equiv.ofBijective rOf hr_bij, fun t ↦ (kOf t : ℤ) - (ρ : ℤ),
    fun t ↦ MulEquiv.ofBijective (α (kOf t) (rOf t) t) (hα_bij t), fun c z t ↦ ?_⟩
  exact hformula c z t

/-! ### Definition 5 (`IsMinimalWrt`), Equation `(Delta)`, and Theorem 5 (`simpleiso`) -/

omit [Finite S] in
/-- **Definition 5** (`main.tex:1056-1062`): `Fin m → S` is *minimal with respect to* a GCA
`F : GCA (Fin m → S)` if there do not exist two nonempty, disjoint subsets `I, J ⊆ Fin m` with
`I ∪ J = Finset.univ` such that `F` preserves both `(∏_{i ∈ I} S)^ℤ` (`coordSubgroup I`) and
`(∏_{i ∈ J} S)^ℤ` (`coordSubgroup J`). -/
def GCA.IsMinimalWrt {m : ℕ} (F : GCA (Fin m → S)) : Prop :=
  ¬ ∃ (I J : Finset (Fin m)),
    I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Finset.univ ∧
    F.PreservesSubgroup (coordSubgroup I) ∧ F.PreservesSubgroup (coordSubgroup J)

omit [Finite S] in
theorem GCA.isMinimalWrt_iff {m : ℕ} {F : GCA (Fin m → S)} :
    F.IsMinimalWrt ↔
      ¬ ∃ (I J : Finset (Fin m)),
        I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Finset.univ ∧
        F.PreservesSubgroup (coordSubgroup I) ∧ F.PreservesSubgroup (coordSubgroup J) := by
  rfl

/-- Cumulative shift along `n` steps starting at coordinate `t`: `∑_{s=0}^{n-1} shift (r^[s] t)`. -/
def pathShift {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (n : ℕ) (t : Fin m) : ℤ :=
  ∑ s ∈ Finset.range n, shift (r^[s] t)

/-- Cycle shift sum `Δ(C(t)) = ∑_{s=0}^{L_t - 1} shift (r^[s] t)` around the cycle of `t`
(`main.tex:1085`, Eq. `Delta`). -/
noncomputable def cycleShift {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (t : Fin m) : ℤ :=
  pathShift r shift (Function.minimalPeriod r t) t

theorem cycleShift_eq {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (t : Fin m) :
    cycleShift r shift t = ∑ s ∈ Finset.range (Function.minimalPeriod r t), shift (r^[s] t) := by
  rfl

private theorem minimalPeriod_pos_perm {m : ℕ} (r : Equiv.Perm (Fin m)) (t : Fin m) :
    0 < Function.minimalPeriod r t := by
  have hord : 0 < orderOf r := orderOf_pos r
  have hper : t ∈ Function.periodicPts r := ⟨orderOf r, hord, by
    change (r ^ orderOf r) t = t
    rw [pow_orderOf_eq_one]; rfl⟩
  exact Function.minimalPeriod_pos_of_mem_periodicPts hper

private theorem iterate_mul_minimalPeriod {α : Type*} (f : α → α) (t : α) (q : ℕ) :
    f^[q * Function.minimalPeriod f t] t = t := by
  rw [mul_comm]
  exact (Function.isPeriodicPt_minimalPeriod f t).mul_const q

private theorem perm_iterate_cancel_right {m : ℕ} (r : Equiv.Perm (Fin m)) (k : ℕ) (x : Fin m) :
    r^[k] (r.symm^[k] x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' r, Function.iterate_succ_apply r.symm, ih,
      Equiv.apply_symm_apply]

private theorem minimalPeriod_apply_perm {m : ℕ} (r : Equiv.Perm (Fin m)) (t : Fin m) :
    Function.minimalPeriod r (r t) = Function.minimalPeriod r t := by
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    change r^[Function.minimalPeriod r t] (r t) = r t
    rw [← Function.iterate_succ_apply r, Function.iterate_succ_apply' r]
    exact congrArg r (Function.isPeriodicPt_minimalPeriod r t)
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    change r^[Function.minimalPeriod r (r t)] t = t
    apply r.injective
    rw [← Function.iterate_succ_apply' r, Function.iterate_succ_apply r]
    exact Function.isPeriodicPt_minimalPeriod r (r t)

private theorem minimalPeriod_iterate_perm {m : ℕ} (r : Equiv.Perm (Fin m)) (k : ℕ) (t : Fin m) :
    Function.minimalPeriod r (r^[k] t) = Function.minimalPeriod r t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply' r, minimalPeriod_apply_perm, ih]

private theorem minimalPeriod_symm_perm {m : ℕ} (r : Equiv.Perm (Fin m)) (t : Fin m) :
    Function.minimalPeriod r.symm t = Function.minimalPeriod r t := by
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    change r.symm^[Function.minimalPeriod r t] t = t
    apply (r.injective.iterate (Function.minimalPeriod r t))
    rw [perm_iterate_cancel_right]
    exact (Function.isPeriodicPt_minimalPeriod r t).symm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    change r^[Function.minimalPeriod r.symm t] t = t
    apply (r.symm.injective.iterate (Function.minimalPeriod r.symm t))
    have h := perm_iterate_cancel_right r.symm (Function.minimalPeriod r.symm t) t
    simp only [Equiv.symm_symm] at h
    rw [h]
    exact (Function.isPeriodicPt_minimalPeriod r.symm t).symm

private theorem pathShift_add {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ)
    (a b : ℕ) (t : Fin m) :
    pathShift r shift (a + b) t = pathShift r shift a t + pathShift r shift b (r^[a] t) := by
  unfold pathShift
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [add_comm a s, Function.iterate_add_apply]

private theorem pathShift_mul_period {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ)
    (q : ℕ) (t : Fin m) :
    pathShift r shift (q * Function.minimalPeriod r t) t = (q : ℤ) * cycleShift r shift t := by
  induction q with
  | zero => simp [pathShift]
  | succ q ih =>
    rw [Nat.succ_mul, pathShift_add, ih, iterate_mul_minimalPeriod]
    change (q : ℤ) * cycleShift r shift t + cycleShift r shift t = _
    push_cast; ring

omit [Finite S] in
private theorem iterate_perm_shift_aut {m : ℕ}
    (F : GCA (Fin m → S)) (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (θ : Fin m → MulAut S)
    (hF : ∀ c z t, F c z t = θ t (c (z + shift t) (r t))) :
    ∀ n : ℕ, ∃ Θ : Fin m → MulAut S, ∀ c z t,
      F^[n] c z t = Θ t (c (z + pathShift r shift n t) (r^[n] t)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ ↦ MulEquiv.refl S, fun c z t ↦ ?_⟩
    simp [pathShift]
  | succ n ih =>
    obtain ⟨Θ, hΘ⟩ := ih
    refine ⟨fun t ↦ (Θ (r t)).trans (θ t), fun c z t ↦ ?_⟩
    rw [Function.iterate_succ_apply', hF, hΘ]
    have hpath : z + shift t + pathShift r shift n (r t) = z + pathShift r shift (n + 1) t := by
      have h1 : n + 1 = 1 + n := Nat.add_comm n 1
      rw [h1, pathShift_add]
      simp only [pathShift, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq,
        Function.iterate_one]
      omega
    rw [hpath, ← Function.iterate_succ_apply r n t]
    rfl

omit [Finite S] in
/-- Characterization of Definition 5 (`IsMinimalWrt`) on `Fin m → S`: for any nontrivial group
`S`, `Fin m → S` is minimal with respect to `F` iff the coordinate permutation `r` consists of a
single cycle. -/
theorem isMinimalWrt_iff_single_cycle {m : ℕ} [Nontrivial S]
    (F : GCA (Fin m → S)) (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (θ : Fin m → MulAut S)
    (hF : ∀ c z t, F c z t = θ t (c (z + shift t) (r t))) :
    F.IsMinimalWrt ↔ ∀ i j : Fin m, ∃ k : ℕ, r^[k] i = j := by
  classical
  have hpres_coord : ∀ I : Finset (Fin m),
      F.PreservesSubgroup (coordSubgroup (S := S) I) ↔ ∀ t : Fin m, t ∉ I → r t ∉ I := by
    intro I
    rw [GCA.preservesSubgroup_iff]
    constructor
    · intro hpres t ht hrt
      obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
      let c : ℤ → Fin m → S := fun _ j ↦ if j = r t then s₀ else 1
      have hcI : ∀ z, c z ∈ coordSubgroup I := fun z j hj ↦ by
        have hne : j ≠ r t := fun h ↦ hj (h ▸ hrt)
        simp [c, hne]
      have h0 : F c 0 t = 1 := hpres c hcI 0 t ht
      rw [hF] at h0
      simp only [c, ↓reduceIte] at h0
      exact hs₀ ((θ t).injective (h0.trans (map_one (θ t)).symm))
    · intro hclosed c hc z t ht
      rw [hF, hc (z + shift t) (r t) (hclosed t ht), map_one]
  constructor
  · intro hmin i j
    let I : Finset (Fin m) := (Finset.range (Function.minimalPeriod r i)).image (fun k ↦ r^[k] i)
    have hI_nonempty : I.Nonempty :=
      ⟨i, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (minimalPeriod_pos_perm r i), rfl⟩⟩
    have hI_fwd : ∀ t ∈ I, r t ∈ I := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
      have hklt : k < Function.minimalPeriod r i := Finset.mem_range.mp hk
      by_cases hk1 : k + 1 < Function.minimalPeriod r i
      · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk1, ?_⟩
        rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply']
      · have hkeq : k + 1 = Function.minimalPeriod r i := by omega
        have hper : r (r^[k] i) = i := by
          rw [← Function.iterate_succ_apply' r k i, Nat.succ_eq_add_one, hkeq]
          exact Function.isPeriodicPt_minimalPeriod r i
        rw [hper]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (minimalPeriod_pos_perm r i), rfl⟩
    have hI_closed : ∀ t : Fin m, t ∉ I → r t ∉ I := by
      intro t ht hrt
      rcases Finset.mem_image.mp hrt with ⟨k, hk, hkeq⟩
      have hper := Function.isPeriodicPt_minimalPeriod r i
      have hmem : t ∈ I := by
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : r t = i := hkeq.symm
          have hsucc : (Function.minimalPeriod r i - 1).succ = Function.minimalPeriod r i :=
            Nat.succ_pred_eq_of_pos (minimalPeriod_pos_perm r i)
          have h2 : r (r^[Function.minimalPeriod r i - 1] i) = i := by
            rw [← Function.iterate_succ_apply' r, hsucc]
            exact hper
          have ht_eq : t = r^[Function.minimalPeriod r i - 1] i := r.injective (h1.trans h2.symm)
          rw [ht_eq]
          exact Finset.mem_image.mpr
            ⟨Function.minimalPeriod r i - 1,
              Finset.mem_range.mpr (Nat.sub_lt (minimalPeriod_pos_perm r i) Nat.zero_lt_one), rfl⟩
        · have hsucc : (k - 1).succ = k := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)
          have h1 : r t = r (r^[k - 1] i) := by
            rw [← Function.iterate_succ_apply' r, hsucc]
            exact hkeq.symm
          have ht_eq : t = r^[k - 1] i := r.injective h1
          rw [ht_eq]
          exact Finset.mem_image.mpr
            ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩
      exact ht hmem
    have hpresI : F.PreservesSubgroup (coordSubgroup (S := S) I) :=
      (hpres_coord I).mpr hI_closed
    let J : Finset (Fin m) := Finset.univ \ I
    have hpresJ : F.PreservesSubgroup (coordSubgroup (S := S) J) := by
      rw [hpres_coord J]
      intro t ht hrt
      have htI : t ∈ I := by
        by_contra hnot
        exact ht (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnot⟩)
      exact (Finset.mem_sdiff.mp hrt).2 (hI_fwd t htI)
    have hj_mem : j ∈ I := by
      by_contra hj
      have hJ_nonempty : J.Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      exact hmin ⟨I, J, hI_nonempty, hJ_nonempty, disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ I), hpresI, hpresJ⟩
    rcases Finset.mem_image.mp hj_mem with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · intro htrans
    rw [GCA.isMinimalWrt_iff]
    rintro ⟨I, J, ⟨i, hi⟩, ⟨j, hj⟩, hdisj, _, hpresI, _⟩
    have hj_not_I : j ∉ I := Finset.disjoint_right.mp hdisj hj
    have hclosed := (hpres_coord I).mp hpresI
    obtain ⟨k, hk⟩ := htrans j i
    have hnot_iter : ∀ s : ℕ, r^[s] j ∉ I := by
      intro s
      induction s with
      | zero => exact hj_not_I
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        exact hclosed _ ih
    exact absurd (hk ▸ hi) (hnot_iter k)

/-- **Equation `(Delta)`** (`main.tex:1085`): there exists a positive iterate `K > 0` such that
`F^[K]` acts on every coordinate `t` as a pure shift by a positive multiple of
`cycleShift r shift t`. -/
theorem exists_pow_eq_pure_shift {m : ℕ} (F : GCA (Fin m → S))
    (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (θ : Fin m → MulAut S)
    (hF : ∀ c z t, F c z t = θ t (c (z + shift t) (r t))) :
    ∃ K : ℕ, 0 < K ∧
      ∀ t : Fin m, ∃ q : ℕ, 0 < q ∧
        ∀ c z, F^[K] c z t = c (z + (q : ℤ) * cycleShift r shift t) t := by
  classical
  have hAut_fin : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S ↦ (f : S → S)) DFunLike.coe_injective
  have : Fintype (MulAut S) := Fintype.ofFinite (MulAut S)
  let d : ℕ := Fintype.card (MulAut S)
  have hd_pos : 0 < d := Fintype.card_pos
  let L : ℕ := m.factorial
  have hL_pos : 0 < L := Nat.factorial_pos m
  have hper_dvd : ∀ t : Fin m, Function.minimalPeriod r t ∣ L := fun t ↦ by
    have hle : Function.minimalPeriod r t ≤ m := by
      let f : Fin (Function.minimalPeriod r t) → Fin m := fun k ↦ r^[k.1] t
      have haux : ∀ a b : Fin (Function.minimalPeriod r t), f a = f b → a.1 < b.1 → False := by
        intro a b hab hlt
        have hper_diff : Function.IsPeriodicPt r (b.1 - a.1) t := by
          have h1 : r^[a.1] (r^[b.1 - a.1] t) = r^[a.1] t := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
            exact hab.symm
          exact (r.injective.iterate a.1) h1
        have hpos_diff : 0 < b.1 - a.1 := by omega
        have hdvd_diff : Function.minimalPeriod r t ∣ b.1 - a.1 :=
          Function.IsPeriodicPt.minimalPeriod_dvd hper_diff
        have hle_diff := Nat.le_of_dvd hpos_diff hdvd_diff
        have hb_lt := b.isLt
        omega
      have hfinj : Function.Injective f := fun a b hab ↦ by
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact absurd hlt (haux a b hab)
        · exact Fin.ext heq
        · exact absurd hgt (haux b a hab.symm)
      have := Fintype.card_le_of_injective f hfinj
      simpa using this
    exact Nat.dvd_factorial (minimalPeriod_pos_perm r t) hle
  obtain ⟨ΘL, hΘL⟩ := iterate_perm_shift_aut F r shift θ hF L
  have hrL_fix : ∀ t : Fin m, r^[L] t = t := fun t ↦ by
    obtain ⟨q, hq⟩ := hper_dvd t
    rw [hq, mul_comm]
    exact iterate_mul_minimalPeriod r t q
  have hpathL : ∀ t : Fin m, pathShift r shift L t =
      ((L / Function.minimalPeriod r t : ℕ) : ℤ) * cycleShift r shift t := fun t ↦ by
    have hmul : L / Function.minimalPeriod r t * Function.minimalPeriod r t = L :=
      Nat.div_mul_cancel (hper_dvd t)
    conv_lhs => rw [← hmul]
    exact pathShift_mul_period r shift _ t
  have hiter_d : ∀ k : ℕ, ∀ c z t,
      (F^[L])^[k] c z t =
        ((ΘL t) ^ k) (c (z + (k : ℤ) * pathShift r shift L t) t) := by
    intro k
    induction k with
    | zero => intro c z t; simp
    | succ k ih =>
      intro c z t
      rw [Function.iterate_succ_apply', hΘL, hrL_fix t, ih, pow_succ', MulAut.mul_apply]
      have hidx : z + pathShift r shift L t + (k : ℤ) * pathShift r shift L t =
          z + ((k + 1 : ℕ) : ℤ) * pathShift r shift L t := by push_cast; ring
      rw [hidx]
  refine ⟨L * d, Nat.mul_pos hL_pos hd_pos, fun t ↦ ?_⟩
  let q : ℕ := d * (L / Function.minimalPeriod r t)
  have hq_pos : 0 < q :=
    Nat.mul_pos hd_pos (Nat.div_pos (Nat.le_of_dvd hL_pos (hper_dvd t))
      (minimalPeriod_pos_perm r t))
  refine ⟨q, hq_pos, fun c z ↦ ?_⟩
  rw [Function.iterate_mul, hiter_d d c z t, pow_card_eq_one, MulAut.one_apply, hpathL t]
  have hidx : z + (d : ℤ) * (((L / Function.minimalPeriod r t : ℕ) : ℤ) * cycleShift r shift t) =
      z + (q : ℤ) * cycleShift r shift t := by dsimp only [q]; push_cast; ring
  rw [hidx]

private theorem cycleShift_apply_perm {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ)
    (t : Fin m) : cycleShift r shift (r t) = cycleShift r shift t := by
  unfold cycleShift pathShift
  rw [minimalPeriod_apply_perm]
  have hpos := minimalPeriod_pos_perm r t
  obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  have hL'' : Function.minimalPeriod r t = L' + 1 := hL'
  have hfix : r^[L' + 1] t = t := by rw [← hL'']; exact Function.isPeriodicPt_minimalPeriod r t
  rw [hL', Finset.sum_range_succ, Finset.sum_range_succ', Function.iterate_zero, id_eq]
  have hshift : ∀ s : ℕ, r^[s] (r t) = r^[s + 1] t :=
    fun s ↦ (Function.iterate_succ_apply r s t).symm
  simp_rw [hshift]
  rw [hfix, add_comm]

private theorem cycleShift_iterate_perm {m : ℕ} (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ)
    (k : ℕ) (t : Fin m) : cycleShift r shift (r^[k] t) = cycleShift r shift t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply' r, cycleShift_apply_perm, ih]

/-- Helper: modular translation `s ↦ (s + k) % L` is a bijection on `Finset.range L`. -/
private theorem sum_range_shift_mod {L : ℕ} (hL : 0 < L) (k : ℕ) (g : ℕ → ℤ) :
    ∑ s ∈ Finset.range L, g ((s + k) % L) = ∑ s ∈ Finset.range L, g s := by
  have hmul_sum : k + (L - k % L) = L * (k / L + 1) := by
    have hdiv : L * (k / L) + k % L = k := Nat.div_add_mod k L
    have hmod : k % L < L := Nat.mod_lt k hL
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine Finset.sum_bij (fun s _ ↦ (s + k) % L)
    (fun s _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hL)) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha b hb heq
    have ha_lt := Finset.mem_range.mp ha
    have hb_lt := Finset.mem_range.mp hb
    have hsimp : ∀ x < L, ((x + k) % L + (L - k % L)) % L = x := fun x hx ↦ by
      rw [Nat.mod_add_mod, add_assoc, hmul_sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have h2 := congrArg (fun u ↦ (u + (L - k % L)) % L) heq
    rwa [hsimp a ha_lt, hsimp b hb_lt] at h2
  · intro b hb
    have hb_lt := Finset.mem_range.mp hb
    refine ⟨(b + (L - k % L)) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
    rw [Nat.mod_add_mod, add_assoc, add_comm (L - k % L) k, hmul_sum,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]

/-- Helper: whenever `cycleShift r shift t₀ = 0`, every path along the cycle of `t₀` is bounded by
`∑_{s < L} |shift (r^[s] t₀)|`. -/
private theorem abs_pathShift_le_of_cycleShift_eq_zero {m : ℕ}
    (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (t₀ : Fin m)
    (hΔ0 : cycleShift r shift t₀ = 0) (k n : ℕ) :
    |pathShift r shift n (r^[k] t₀)| ≤
      ∑ s ∈ Finset.range (Function.minimalPeriod r t₀), |shift (r^[s] t₀)| := by
  let L := Function.minimalPeriod r t₀
  have hL_pos : 0 < L := minimalPeriod_pos_perm r t₀
  have hper_eq : Function.minimalPeriod r (r^[k] t₀) = L := minimalPeriod_iterate_perm r k t₀
  let q := n / L
  let rem := n % L
  have hdiv : q * L + rem = n := by rw [mul_comm]; exact Nat.div_add_mod n L
  have hΔk : cycleShift r shift (r^[k] t₀) = 0 := by rw [cycleShift_iterate_perm, hΔ0]
  have hpath : pathShift r shift n (r^[k] t₀) = pathShift r shift rem (r^[k] t₀) := by
    rw [← hdiv, pathShift_add]
    have hmul : pathShift r shift (q * L) (r^[k] t₀) = 0 := by
      rw [← hper_eq, pathShift_mul_period, hΔk, mul_zero]
    have hfix : r^[q * L] (r^[k] t₀) = r^[k] t₀ := by
      rw [← hper_eq]; exact iterate_mul_minimalPeriod r _ q
    rw [hmul, hfix, zero_add]
  rw [hpath]
  unfold pathShift
  calc
    |∑ s ∈ Finset.range rem, shift (r^[s] (r^[k] t₀))|
        ≤ ∑ s ∈ Finset.range rem, |shift (r^[s] (r^[k] t₀))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range L, |shift (r^[s] (r^[k] t₀))| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt (Nat.mod_lt n hL_pos)))
        (fun _ _ _ ↦ abs_nonneg _)
    _ = ∑ s ∈ Finset.range L, |shift (r^[(s + k) % L] t₀)| := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Function.iterate_add_apply]
      have hdivsk : (s + k) / L * L + (s + k) % L = s + k := by
        rw [mul_comm]; exact Nat.div_add_mod (s + k) L
      conv_lhs => rw [← hdivsk, add_comm, Function.iterate_add_apply, iterate_mul_minimalPeriod]
    _ = ∑ s ∈ Finset.range L, |shift (r^[s] t₀)| :=
      sum_range_shift_mod hL_pos k (fun s ↦ |shift (r^[s] t₀)|)

/-- Helper: if `r^[k] t = t₀`, then `t` lies in the forward orbit of `t₀`. -/
private theorem exists_iterate_eq_of_iterate_eq {m : ℕ} (r : Equiv.Perm (Fin m))
    (t t₀ : Fin m) (k : ℕ) (hhit : r^[k] t = t₀) :
    ∃ a : ℕ, t = r^[a] t₀ := by
  let L := Function.minimalPeriod r t₀
  have hL_pos : 0 < L := minimalPeriod_pos_perm r t₀
  let a := (L - k % L) % L
  refine ⟨a, ?_⟩
  apply (r.injective.iterate k)
  rw [hhit, ← Function.iterate_add_apply]
  have hdvd_sum : L ∣ k + a := by
    dsimp only [a]
    have hkmod : k % L < L := Nat.mod_lt k hL_pos
    have hdivk : L * (k / L) + k % L = k := Nat.div_add_mod k L
    by_cases h0 : k % L = 0
    · simp only [h0, Nat.sub_zero, Nat.mod_self, add_zero]
      exact ⟨k / L, by omega⟩
    · rw [Nat.mod_eq_of_lt (by omega : L - k % L < L)]
      refine ⟨k / L + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
  rcases hdvd_sum with ⟨q, hq⟩
  rw [hq, mul_comm, iterate_mul_minimalPeriod]

/-- **Theorem 5** (`main.tex:1067-1092`, `simpleiso`) — complete four-way equivalence on
`Fin m → S` (`S` finite non-abelian simple):
for an injective GCA `F c z t = θ t (c (z + shift t) (r t))`,
1. `F.IsExpansive`
2. `F.IsTopologicallyMixing`
3. `F.IsTopologicallyTransitive`
4. `∀ t : Fin m, cycleShift r shift t ≠ 0`
are all equivalent. -/
theorem simpleProd_expansive_mixing_transitive_iff {m : ℕ}
    (hsimple : IsSimpleGroup S)
    (F : GCA (Fin m → S)) (hinj : Function.Injective F)
    (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (θ : Fin m → MulAut S)
    (hF : ∀ c z t, F c z t = θ t (c (z + shift t) (r t))) :
    (F.IsExpansive ↔ ∀ t : Fin m, cycleShift r shift t ≠ 0) ∧
    (F.IsTopologicallyMixing ↔ ∀ t : Fin m, cycleShift r shift t ≠ 0) ∧
    (F.IsTopologicallyTransitive ↔ ∀ t : Fin m, cycleShift r shift t ≠ 0) := by
  classical
  let _ : IsSimpleGroup S := hsimple
  -- Step 1: `(∀ t, cycleShift ≠ 0) → F.IsExpansive` via `exists_pow_eq_pure_shift`.
  have hcycle_to_exp : (∀ t : Fin m, cycleShift r shift t ≠ 0) → F.IsExpansive := by
    intro hΔ
    obtain ⟨K, hK_pos, hK_spec⟩ := exists_pow_eq_pure_shift F r shift θ hF
    choose q hq_pos hq_eq using hK_spec
    let Δ' : Fin m → ℤ := fun t ↦ (q t : ℤ) * cycleShift r shift t
    have hΔ'_ne : ∀ t : Fin m, Δ' t ≠ 0 := fun t ↦
      mul_ne_zero (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hq_pos t))) (hΔ t)
    have hzpow_mul_K : ∀ (a : ℤ) (c : ℤ → Fin m → S) (z : ℤ) (t : Fin m),
        F.zpow hinj (a * (K : ℤ)) c z t = c (z + a * Δ' t) t := by
      have hnat : ∀ (k : ℕ) (c : ℤ → Fin m → S) (z : ℤ) (t : Fin m),
          F.zpow hinj ((k : ℤ) * (K : ℤ)) c z t = c (z + (k : ℤ) * Δ' t) t := by
        intro k
        induction k with
        | zero => intro c z t; simp
        | succ k ih =>
          intro c z t
          have harg : ((k + 1 : ℕ) : ℤ) * (K : ℤ) = (K : ℤ) + (k : ℤ) * (K : ℤ) := by
            push_cast; ring
          rw [harg, GCA.zpow_add, GCA.zpow_natCast, GCA.pow_apply, hq_eq t, ih]
          congr 1; dsimp only [Δ']; push_cast; ring
      intro a c z t
      cases a with
      | ofNat k => exact hnat k c z t
      | negSucc k =>
        let y := F.zpow hinj (Int.negSucc k * (K : ℤ)) c
        have h1 : F.zpow hinj (((k + 1 : ℕ) : ℤ) * (K : ℤ)) y = c := by
          dsimp only [y]
          rw [← GCA.zpow_add]
          have hsum : ((k + 1 : ℕ) : ℤ) * (K : ℤ) + Int.negSucc k * (K : ℤ) = 0 := by
            change ((k + 1 : ℕ) : ℤ) * (K : ℤ) + -((k + 1 : ℕ) : ℤ) * (K : ℤ) = 0
            ring
          rw [hsum, GCA.zpow_zero, GCA.id_apply]
        have h2 := congrFun (congrFun h1 (z + Int.negSucc k * Δ' t)) t
        rw [hnat (k + 1) y] at h2
        have harg : z + Int.negSucc k * Δ' t + ((k + 1 : ℕ) : ℤ) * Δ' t = z := by
          change z + -((k + 1 : ℕ) : ℤ) * Δ' t + ((k + 1 : ℕ) : ℤ) * Δ' t = z
          ring
        rw [harg] at h2
        exact h2
    rw [F.isExpansive_iff_exists_window_zpow hinj]
    let M : ℕ := Finset.univ.sup fun t : Fin m ↦ (Δ' t).natAbs
    refine ⟨M, fun c hc ↦ ?_⟩
    ext z t
    let step : ℤ := Δ' t
    have hstep_ne : step ≠ 0 := hΔ'_ne t
    let r_rem : ℤ := z % |step|
    have hpos_abs : 0 < |step| := abs_pos.mpr hstep_ne
    have hr_nn : 0 ≤ r_rem := Int.emod_nonneg z (ne_of_gt hpos_abs)
    have hr_lt : r_rem < |step| := Int.emod_lt_of_pos z hpos_abs
    have hr_le_M : |r_rem| ≤ (M : ℤ) := by
      have hle1 : |r_rem| ≤ |step| := by rw [abs_of_nonneg hr_nn]; exact le_of_lt hr_lt
      have hle2 : (Δ' t).natAbs ≤ M :=
        Finset.le_sup (f := fun t : Fin m ↦ (Δ' t).natAbs) (Finset.mem_univ t)
      have hle3 : |step| ≤ (M : ℤ) := by
        dsimp only [step]; rw [← Int.natCast_natAbs]; exact_mod_cast hle2
      exact le_trans hle1 hle3
    have hdiv : |step| * (z / |step|) + r_rem = z := Int.mul_ediv_add_emod z |step|
    let a : ℤ := if 0 ≤ step then z / |step| else -(z / |step|)
    have hz_eq : r_rem + a * step = z := by
      dsimp only [a]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hdiv ⊢; linarith
      · have hneg : |step| = -step := abs_of_neg (not_le.mp h0)
        rw [hneg] at hdiv ⊢; linarith
    have hval := congrFun (hc (a * (K : ℤ)) r_rem hr_le_M) t
    rw [hzpow_mul_K a c r_rem t, hz_eq] at hval
    exact hval
  -- Step 2: `(∀ t, cycleShift ≠ 0) → F.IsTopologicallyMixing`.
  have hcycle_to_mix : (∀ t : Fin m, cycleShift r shift t ≠ 0) → F.IsTopologicallyMixing := by
    intro hΔ
    rw [F.isTopologicallyMixing_iff_cylinders]
    intro R u v
    have hlarge_each : ∀ t : Fin m, ∃ N : ℕ, ∀ n ≥ N, 2 * (R : ℤ) < |pathShift r shift n t| := by
      intro t
      let L := Function.minimalPeriod r t
      have hL_pos : 0 < L := minimalPeriod_pos_perm r t
      let B : ℤ := ∑ s ∈ Finset.range L, |shift (r^[s] t)|
      have hB_rem : ∀ rem < L, |pathShift r shift rem t| ≤ B := fun rem hrem ↦ by
        unfold pathShift
        calc
          |∑ s ∈ Finset.range rem, shift (r^[s] t)|
              ≤ ∑ s ∈ Finset.range rem, |shift (r^[s] t)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range L, |shift (r^[s] t)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hrem))
              (fun _ _ _ ↦ abs_nonneg _)
      let q₀ : ℕ := (2 * R + B.toNat + 1)
      refine ⟨q₀ * L, fun n hn ↦ ?_⟩
      let q := n / L
      let rem := n % L
      have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le hL_pos).mpr hn
      have hdiv : q * L + rem = n := by rw [mul_comm]; exact Nat.div_add_mod n L
      have hpath :
          pathShift r shift n t = (q : ℤ) * cycleShift r shift t + pathShift r shift rem t := by
        rw [← hdiv, pathShift_add, pathShift_mul_period, iterate_mul_minimalPeriod]
      have hΔ_abs : 1 ≤ |cycleShift r shift t| := by
        have hpos : 0 < |cycleShift r shift t| := abs_pos.mpr (hΔ t)
        omega
      have hrem_bd : |pathShift r shift rem t| ≤ B := hB_rem rem (Nat.mod_lt n hL_pos)
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have htri : |((q : ℤ) * cycleShift r shift t)| - |pathShift r shift rem t| ≤
          |pathShift r shift n t| := by
        rw [hpath]
        have := abs_sub_abs_le_abs_add ((q : ℤ) * cycleShift r shift t) (pathShift r shift rem t)
        linarith
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at htri
      have hq_mul : (q : ℤ) ≤ (q : ℤ) * |cycleShift r shift t| :=
        le_mul_of_one_le_right (Int.natCast_nonneg q) hΔ_abs
      have hq_gt : 2 * (R : ℤ) + B < (q : ℤ) := by
        have : (q₀ : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge
        dsimp only [q₀] at this
        omega
      linarith
    choose Nt hNt using hlarge_each
    let N : ℕ := Finset.univ.sup Nt
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨Θ, hΘ⟩ := iterate_perm_shift_aut F r shift θ hF n
    have hdisj : ∀ t : Fin m, 2 * (R : ℤ) < |pathShift r shift n t| := fun t ↦
      hNt t n (le_trans (Finset.le_sup (Finset.mem_univ t)) hn)
    have hr_pow_apply : ∀ (k : ℕ) (t : Fin m), (r ^ k) t = r^[k] t := fun k ↦ by
      induction k with
      | zero => intro t; rfl
      | succ k ih =>
        intro t
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
    let r_n : Equiv.Perm (Fin m) := r ^ n
    let c : ℤ → Fin m → S := fun z s ↦
      if |z| ≤ (R : ℤ) then u z s
      else
        let t := r_n.symm s
        if |z - pathShift r shift n t| ≤ (R : ℤ) then
          (Θ t).symm (v (z - pathShift r shift n t) t)
        else 1
    refine ⟨c, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · ext s; simp [c, hj]
    · ext t
      rw [hΘ c j t]
      have hnot_in : ¬ |j + pathShift r shift n t| ≤ (R : ℤ) := by
        intro hle
        have h1 := abs_le.mp hj
        have h2 := abs_le.mp hle
        have h3 := hdisj t
        have h4 : |pathShift r shift n t| ≤ 2 * (R : ℤ) := by rw [abs_le]; omega
        omega
      have hsymm : r_n.symm (r^[n] t) = t := by
        rw [← hr_pow_apply n t]; exact Equiv.symm_apply_apply r_n t
      have hsub : j + pathShift r shift n t - pathShift r shift n t = j := by omega
      dsimp only [c]
      simp only [hnot_in, ↓reduceIte, hsymm, hsub, hj, MulEquiv.apply_symm_apply]
  -- Step 3: `F.IsTopologicallyTransitive → ∀ t, cycleShift r shift t ≠ 0`.
  have htrans_to_cycle : F.IsTopologicallyTransitive → ∀ t : Fin m, cycleShift r shift t ≠ 0 := by
    intro htr t₀ hΔ0
    rw [F.isTopologicallyTransitive_iff_cylinders] at htr
    let L := Function.minimalPeriod r t₀
    let B : ℕ := ∑ s ∈ Finset.range L, (shift (r^[s] t₀)).natAbs
    have hpath_bd : ∀ n : ℕ, |pathShift r shift n t₀| ≤ (B : ℤ) := fun n ↦ by
      have h := abs_pathShift_le_of_cycleShift_eq_zero r shift t₀ hΔ0 0 n
      have hB : (∑ s ∈ Finset.range L, |shift (r^[s] t₀)|) = (B : ℤ) := by
        dsimp only [B]
        have hcast : ∀ k : ℕ,
            (∑ s ∈ Finset.range k, |shift (r^[s] t₀)|) =
              ((∑ s ∈ Finset.range k, (shift (r^[s] t₀)).natAbs : ℕ) : ℤ) := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, ih, Int.natCast_natAbs]
        exact hcast L
      exact le_trans h (le_of_eq hB)
    obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
    let v : ℤ → Fin m → S := fun _ _ ↦ s₀
    obtain ⟨n, c, hc1, hcv⟩ := htr B 1 v
    obtain ⟨Θ, hΘ⟩ := iterate_perm_shift_aut F r shift θ hF n
    have h0 := congrFun (hcv 0 (by simp)) t₀
    rw [hΘ c 0 t₀, zero_add] at h0
    have h1 := congrFun (hc1 (pathShift r shift n t₀) (hpath_bd n)) (r^[n] t₀)
    simp only [Pi.one_apply] at h1
    rw [h1, map_one] at h0
    exact hs₀ h0.symm
  -- Step 4: `F.IsExpansive → ∀ t, cycleShift r shift t ≠ 0`.
  have hexp_to_cycle : F.IsExpansive → ∀ t : Fin m, cycleShift r shift t ≠ 0 := by
    intro hexp t₀ hΔ0
    obtain ⟨M, hM⟩ := (F.isExpansive_iff_exists_window_zpow hinj).mp hexp
    let L := Function.minimalPeriod r t₀
    have hL_pos : 0 < L := minimalPeriod_pos_perm r t₀
    let B : ℤ := ∑ s ∈ Finset.range L, |shift (r^[s] t₀)|
    have hFinv_apply : ∀ c z t,
        F.invOfInjective hinj c z t =
          (θ (r.symm t)).symm (c (z - shift (r.symm t)) (r.symm t)) := by
      intro c z t
      let x : ℤ → Fin m → S :=
        fun w s ↦ (θ (r.symm s)).symm (c (w - shift (r.symm s)) (r.symm s))
      have hFx : F x = c := by
        ext w s; rw [hF x w s]; simp [x]
      have hx : F.invOfInjective hinj c = x := by
        apply hinj; rw [GCA.apply_invOfInjective, hFx]
      exact congrFun (congrFun hx z) t
    let shift_inv : Fin m → ℤ := fun t ↦ -shift (r.symm t)
    have hper_symm : Function.minimalPeriod r.symm t₀ = L := minimalPeriod_symm_perm r t₀
    have hsymm_eq : ∀ s < L, r.symm (r.symm^[s] t₀) = r^[L - 1 - s] t₀ := fun s hs ↦ by
      apply (r.injective.iterate (s + 1))
      have hlhs : r^[s + 1] (r.symm (r.symm^[s] t₀)) = t₀ := by
        rw [← Function.iterate_succ_apply' r.symm, perm_iterate_cancel_right]
      have hrhs : r^[s + 1] (r^[L - 1 - s] t₀) = t₀ := by
        rw [← Function.iterate_add_apply, show (s + 1) + (L - 1 - s) = L by omega]
        exact Function.isPeriodicPt_minimalPeriod r t₀
      exact hlhs.trans hrhs.symm
    have hΔ_inv : cycleShift r.symm shift_inv t₀ = 0 := by
      unfold cycleShift pathShift
      rw [hper_symm]
      have hsum_neg :
          ∑ s ∈ Finset.range L, shift_inv (r.symm^[s] t₀) =
          -(∑ s ∈ Finset.range L, shift (r^[s] t₀)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun s _ ↦ L - 1 - s)
          (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))
          (fun a ha b hb h ↦ by
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
          (fun b hb ↦ ⟨L - 1 - b,
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega),
            by have := Finset.mem_range.mp hb; omega⟩) ?_
        intro s hs
        dsimp only [shift_inv]
        rw [hsymm_eq s (Finset.mem_range.mp hs)]
      rw [hsum_neg, show (∑ s ∈ Finset.range L, shift (r^[s] t₀)) = cycleShift r shift t₀ from rfl,
        hΔ0, neg_zero]
    have hB_inv_eq :
        (∑ s ∈ Finset.range (Function.minimalPeriod r.symm t₀),
          |shift_inv (r.symm^[s] t₀)|) = B := by
      rw [hper_symm]
      dsimp only [B]
      refine Finset.sum_bij (fun s _ ↦ L - 1 - s)
        (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))
        (fun a ha b hb h ↦ by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun b hb ↦ ⟨L - 1 - b,
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega),
          by have := Finset.mem_range.mp hb; omega⟩) ?_
      intro s hs
      dsimp only [shift_inv]
      rw [abs_neg, hsymm_eq s (Finset.mem_range.mp hs)]
    obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
    let z₀ : ℤ := (M : ℤ) + B + 1
    let c : ℤ → Fin m → S := fun z t ↦ if z = z₀ ∧ t = t₀ then s₀ else 1
    have hc_ne : c ≠ 1 := fun h1 ↦ hs₀ (by simpa [c] using congrFun (congrFun h1 z₀) t₀)
    apply hc_ne
    apply hM c
    intro n j hj
    ext t
    have hj_bd := abs_le.mp hj
    cases n with
    | ofNat k =>
      change F.zpow hinj (k : ℤ) c j t = 1
      rw [GCA.zpow_natCast, GCA.pow_apply]
      obtain ⟨Θ, hΘ⟩ := iterate_perm_shift_aut F r shift θ hF k
      rw [hΘ c j t]
      by_cases hhit : r^[k] t = t₀
      · obtain ⟨a, rfl⟩ := exists_iterate_eq_of_iterate_eq r t t₀ k hhit
        have hbd : -B ≤ pathShift r shift k (r^[a] t₀) ∧ pathShift r shift k (r^[a] t₀) ≤ B :=
          abs_le.mp (abs_pathShift_le_of_cycleShift_eq_zero r shift t₀ hΔ0 a k)
        have hne_z : j + pathShift r shift k (r^[a] t₀) ≠ z₀ := by dsimp only [z₀]; omega
        simp only [c, hne_z, false_and, ↓reduceIte, map_one]
      · simp only [c, hhit, and_false, ↓reduceIte, map_one]
    | negSucc k =>
      rw [GCA.zpow_negSucc, GCA.pow_apply]
      obtain ⟨Θ, hΘ⟩ := iterate_perm_shift_aut (F.invOfInjective hinj) r.symm shift_inv
        (fun s ↦ (θ (r.symm s)).symm)
        (fun x w s ↦ by rw [hFinv_apply]; dsimp only [shift_inv]; rw [sub_eq_add_neg]) (k + 1)
      rw [hΘ c j t]
      by_cases hhit : r.symm^[k + 1] t = t₀
      · obtain ⟨a, rfl⟩ := exists_iterate_eq_of_iterate_eq r.symm t t₀ (k + 1) hhit
        have hbd := abs_pathShift_le_of_cycleShift_eq_zero r.symm shift_inv t₀ hΔ_inv a (k + 1)
        rw [hB_inv_eq] at hbd
        have hbd' := abs_le.mp hbd
        have hne_z : j + pathShift r.symm shift_inv (k + 1) (r.symm^[a] t₀) ≠ z₀ := by
          dsimp only [z₀]; omega
        simp only [c, hne_z, false_and, ↓reduceIte, map_one, Pi.one_apply]
      · simp only [c, hhit, and_false, ↓reduceIte, map_one, Pi.one_apply]
  exact ⟨⟨hexp_to_cycle, hcycle_to_exp⟩,
    ⟨fun hmix ↦ htrans_to_cycle hmix.isTopologicallyTransitive, hcycle_to_mix⟩,
    ⟨htrans_to_cycle, fun hΔ ↦ (hcycle_to_mix hΔ).isTopologicallyTransitive⟩⟩

/-- **Theorem 5** (`main.tex:1067`, `simpleiso`): for any finite non-abelian simple group `S`,
`m : ℕ`, and injective GCA `F` on `Fin m → S`, `F` is topologically transitive if and only if
`F` is expansive (and also if and only if `F` is topologically mixing). -/
theorem isTopologicallyTransitive_iff_isExpansive_of_nonabelian_simple_prod {m : ℕ}
    (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (F : GCA (Fin m → S)) (hinj : Function.Injective F) :
    F.IsTopologicallyTransitive ↔ F.IsExpansive := by
  obtain ⟨r, shift, θ, hF⟩ := simpleProd_gca_structure hsimple hnonab F hinj
  have h := simpleProd_expansive_mixing_transitive_iff hsimple F hinj r shift θ hF
  exact h.2.2.trans h.1.symm

theorem isTopologicallyMixing_of_isExpansive_nonabelian_simple_prod {m : ℕ}
    (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (F : GCA (Fin m → S)) (hexp : F.IsExpansive) :
    F.IsTopologicallyMixing := by
  have hinj : Function.Injective F := (F.isExpansive_iff.mp hexp).1.1
  obtain ⟨r, shift, θ, hF⟩ := simpleProd_gca_structure hsimple hnonab F hinj
  have h := simpleProd_expansive_mixing_transitive_iff hsimple F hinj r shift θ hF
  exact h.2.1.mpr (h.1.mp hexp)

end NonAbelianSimpleProd

end Papers.arxiv_2510_14568
