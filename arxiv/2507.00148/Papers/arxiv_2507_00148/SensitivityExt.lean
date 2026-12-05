module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Sensitivity

/-!
# Improved Sensitivity/Certificate Bounds and Alternative Sensitivity Measures

This module formalizes Section 3.2 and Appendix B of *Sensitivity and Query Complexity under
Uncertainty* (`arXiv:2507.00148`):

- Theorem 3.6 (`thm_senstr`): structure of inputs maximizing `s_u^(1)`, `s_u^(0)`, and `s_u^(u)`.
- Lemma 3.7 (`lem_usen_sen`): `s_u^(u)(f) ≤ 2 * s(f) - 1`.
- Theorem 3.8 (`thm_ccstr`): `cc_u^(1)(f) = k₁` and `cc_u^(0)(f) = k₂`.
- Tightness for `MAJ_{2n+1}` (`majFun_sensitivity_bounds`).
- Appendix B (`claim_alt_sensitivity`, `alt_sensitivity_linear_equiv`): `stbs` and `stys`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Section 3.2: Improved Bounds for Sensitivity and Certificate Complexity -/

/-- **Theorem 3.6 (`thm:senstr`) of `arXiv:2507.00148`**:
- `s_u^(1)(f)` is attained at `ofPartial p` for a prime implicant `p` (and `s_u(f, x) ≤ s_u(f, y)`
  whenever `y ⊑ x` with `y` a prime implicant).
- `s_u^(0)(f)` is attained at `ofPartial p` for a prime implicate `p`.
- `s_u^(u)(f)` is attained at an input `x` containing **exact one** `unknown` bit. -/
theorem thm_senstr {n : ℕ} (f : Cslib.BooleanFunction n) :
    (∀ x : K3String n, hazardFreeExt f x = .true →
      ∃ p, IsPrimeImplicant f p ∧ uSensitivityAt f x ≤ uSensitivityAt f (ofPartial p)) ∧
    (∀ x : K3String n, hazardFreeExt f x = .false →
      ∃ p, IsPrimeImplicate f p ∧ uSensitivityAt f x ≤ uSensitivityAt f (ofPartial p)) ∧
    (∀ x : K3String n, hazardFreeExt f x = .unknown →
      ∃ y : K3String n, hazardFreeExt f y = .unknown ∧ unknownCount y = 1 ∧
        uSensitivityAt f x ≤ uSensitivityAt f y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have himp : IsImplicant f (toPartial x) := by
      rw [isImplicant_iff_hazardFreeExt, ofPartial_toPartial]; exact hx
    obtain ⟨p, hp, hsub⟩ := exists_primeImplicant_sub himp
    refine ⟨p, hp, ?_⟩
    have hle : InfoLEVec (ofPartial p) x := by
      rw [← ofPartial_toPartial x]
      exact subAssignment_iff_infoLEVec.mp hsub
    have hsub_coords : uSensitiveCoords f x ⊆ uSensitiveCoords f (ofPartial p) := by
      intro i hi
      have hsens := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hip : i ∈ Cslib.QueryComplexity.support p
      · exact isUSensitiveCoord_of_isPrimeImplicant hp hip
      · exfalso
        -- If `i ∉ support p`, changing `x i` cannot change `f̃(x) = true` because `ofPartial p`
        -- already forces `true` without fixing `i`!
        obtain ⟨v, hv⟩ := hsens
        have hle' : InfoLEVec (ofPartial p) (Function.update x i v) := fun j => by
          by_cases hji : j = i
          · subst hji
            have hpi : p j = none := by
              rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hip
              cases h : p j with
              | none => rfl
              | some b => exact absurd ⟨b, h⟩ hip
            simp [ofPartial_apply, hpi]
          · simp [Function.update_of_ne hji, hle j]
        have hmono := hazardFreeExt_mono f hle'
        rw [isImplicant_iff_hazardFreeExt.mp hp.1,
          Cslib.Logic.Kleene.Value.true_infoLE_iff] at hmono
        exact hv (hmono.trans hx.symm)
    exact Finset.card_le_card hsub_coords
  · intro x hx
    have himp : IsImplicate f (toPartial x) := by
      rw [isImplicate_iff_hazardFreeExt, ofPartial_toPartial]; exact hx
    obtain ⟨p, hp, hsub⟩ := exists_primeImplicate_sub himp
    refine ⟨p, hp, ?_⟩
    have hle : InfoLEVec (ofPartial p) x := by
      rw [← ofPartial_toPartial x]
      exact subAssignment_iff_infoLEVec.mp hsub
    have hsub_coords : uSensitiveCoords f x ⊆ uSensitiveCoords f (ofPartial p) := by
      intro i hi
      have hsens := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hip : i ∈ Cslib.QueryComplexity.support p
      · exact isUSensitiveCoord_of_isPrimeImplicate hp hip
      · exfalso
        obtain ⟨v, hv⟩ := hsens
        have hle' : InfoLEVec (ofPartial p) (Function.update x i v) := fun j => by
          by_cases hji : j = i
          · subst hji
            have hpi : p j = none := by
              rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hip
              cases h : p j with
              | none => rfl
              | some b => exact absurd ⟨b, h⟩ hip
            simp [ofPartial_apply, hpi]
          · simp [Function.update_of_ne hji, hle j]
        have hmono := hazardFreeExt_mono f hle'
        rw [isImplicate_iff_hazardFreeExt.mp hp.1,
          Cslib.Logic.Kleene.Value.false_infoLE_iff] at hmono
        exact hv (hmono.trans hx.symm)
    exact Finset.card_le_card hsub_coords
  · intro x hx
    -- Pick a `u`-input `y` refining `x` (`x ⊑ y`) that minimizes `unknownCount y`.
    let S := Finset.univ.filter fun y : K3String n => InfoLEVec x y ∧ hazardFreeExt f y = .unknown
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => .refl _, hx⟩
    obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S unknownCount ⟨x, hxS⟩
    obtain ⟨hxy, hfy⟩ := (Finset.mem_filter.mp hyS).2
    -- Show `unknownCount y = 1`: it is `≥ 1` because `f̃(y) = u`, and if `≥ 2`, there is a
    -- hypercube edge `z` in `res(y)` with `f̃(z) = u` and strictly fewer `u`s, contradicting
    -- minimality (actually even simpler: pick a resolution `y₀ ∈ Res(y)` with `f y₀ = 0` and
    -- `y₁ ∈ Res(y)` with `f y₁ = 1`, walk from `y₀` to `y₁` flipping one coordinate at a time
    -- until `f` flips; that edge gives `z` with `y ⊑ z`, `f̃(z) = u`, `unknownCount z = 1`!).
    obtain ⟨⟨w0, hw0, hfw0⟩, ⟨w1, hw1, hfw1⟩⟩ := (hazardFreeExt_eq_unknown_iff f y).mp hfy
    -- Find an adjacent pair `u0, u1 ∈ Res(y)` differing at a single index `j` with `f u0 ≠ f u1`.
    have hedge : ∃ (u0 : Cslib.BitString n) (j : Fin n),
        u0 ∈ resolutions y ∧ Function.update u0 j (!u0 j) ∈ resolutions y ∧
          f u0 ≠ f (Function.update u0 j (!u0 j)) := by
      have hwalk : ∀ (k : ℕ) (a b : Cslib.BitString n),
          a ∈ resolutions y → b ∈ resolutions y → f a ≠ f b →
          (Finset.univ.filter fun i : Fin n => a i ≠ b i).card ≤ k →
          ∃ (u0 : Cslib.BitString n) (j : Fin n),
            u0 ∈ resolutions y ∧ Function.update u0 j (!u0 j) ∈ resolutions y ∧
              f u0 ≠ f (Function.update u0 j (!u0 j)) := by
        intro k
        induction k with
        | zero =>
          intro a b _ _ hfab hcard
          have hem : (Finset.univ.filter fun i : Fin n => a i ≠ b i) = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
          have hab : a = b := funext fun i => by
            by_contra hne
            have : i ∈ Finset.univ.filter fun i : Fin n => a i ≠ b i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [hem] at this; exact Finset.notMem_empty i this
          exact absurd (hab ▸ rfl) hfab
        | succ k ih =>
          intro a b ha hb hfab hcard
          by_cases h0 : (Finset.univ.filter fun i : Fin n => a i ≠ b i).card = 0
          · exact ih a b ha hb hfab (by omega)
          · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
            have haj : a j ≠ b j := (Finset.mem_filter.mp hj).2
            let a' : Cslib.BitString n := Function.update a j (!a j)
            have ha' : a' ∈ resolutions y := by
              rw [mem_resolutions_iff] at ha hb ⊢
              intro i c hyi
              by_cases hij : i = j
              · subst hij
                have hbj : b i = c := hb i c hyi
                have haj' : a i = c := ha i c hyi
                exact absurd (haj'.trans hbj.symm) haj
              · simp [a', hij, ha i c hyi]
            by_cases hfa' : f a ≠ f a'
            · exact ⟨a, j, ha, ha', hfa'⟩
            · push Not at hfa'
              have ha'b : (Finset.univ.filter fun i : Fin n => a' i ≠ b i).card ≤ k := by
                have hsub : (Finset.univ.filter fun i : Fin n => a' i ≠ b i) =
                    (Finset.univ.filter fun i : Fin n => a i ≠ b i).erase j := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  by_cases hij : i = j
                  · subst hij
                    have hbj : b i = !a i := by
                      cases ha_i : a i <;> cases hb_i : b i <;> simp_all
                    simp [a', hbj]
                  · simp [a', hij]
                rw [hsub, Finset.card_erase_of_mem hj]
                omega
              exact ih a' b ha' hb (hfa'.symm ▸ hfab) ha'b
      exact hwalk n w0 w1 hw0 hw1 (by rw [hfw0, hfw1]; decide)
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    obtain ⟨u0, j, hu0, hu1, hfu⟩ := hedge
    let z : K3String n := Function.update (ofBitString u0) j .unknown
    have hzx : InfoLEVec x z := fun i => by
      have hyz : Cslib.Logic.Kleene.Value.InfoLE (y i) (z i) := by
        by_cases hij : i = j
        · subst hij
          have hyj : y i = .unknown := by
            cases hyi : y i with
            | unknown => rfl
            | false =>
              have h0 := mem_resolutions_iff.mp hu0 i false hyi
              have h1 := mem_resolutions_iff.mp hu1 i false hyi
              simp [h0] at h1
            | true =>
              have h0 := mem_resolutions_iff.mp hu0 i true hyi
              have h1 := mem_resolutions_iff.mp hu1 i true hyi
              simp [h0] at h1
          rw [hyj]; exact Cslib.Logic.Kleene.Value.unknown_infoLE _
        · simp only [z, Function.update_of_ne hij]
          exact mem_resolutions_iff_infoLE.mp hu0 i
      exact (hxy i).trans hyz
    have hfz : hazardFreeExt f z = .unknown := by
      rw [hazardFreeExt_eq_unknown_iff]
      have hz0 : u0 ∈ resolutions z := mem_resolutions_iff.mpr fun i b hi => by
        by_cases hij : i = j
        · subst hij; simp [z] at hi
        · simp only [z, Function.update_of_ne hij, ofBitString_apply,
            Cslib.Logic.Kleene.Value.ofBool_inj] at hi
          exact hi
      have hz1 : Function.update u0 j (!u0 j) ∈ resolutions z :=
        mem_resolutions_iff.mpr fun i b hi => by
          by_cases hij : i = j
          · subst hij; simp [z] at hi
          · simp only [z, Function.update_of_ne hij, ofBitString_apply,
              Cslib.Logic.Kleene.Value.ofBool_inj] at hi
            simp [hij, hi]
      cases hfu0 : f u0 with
      | false =>
        have hfu1 : f (Function.update u0 j (!u0 j)) = true :=
          Bool.eq_true_of_not_eq_false (fun h => hfu (hfu0.trans h.symm))
        exact ⟨⟨u0, hz0, hfu0⟩, ⟨_, hz1, hfu1⟩⟩
      | true =>
        have hfu1 : f (Function.update u0 j (!u0 j)) = false :=
          Bool.eq_false_of_not_eq_true (fun h => hfu (hfu0.trans h.symm))
        exact ⟨⟨_, hz1, hfu1⟩, ⟨u0, hz0, hfu0⟩⟩
    have hz_cnt : unknownCount z = 1 := by
      have hset : (Finset.univ.filter fun i : Fin n => z i = .unknown) = {j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hij : i = j
        · subst hij; simp [z]
        · simp [z, hij, ofBitString_apply, Cslib.Logic.Kleene.Value.ofBool_ne_unknown]
      rw [unknownCount_eq_card, hset, Finset.card_singleton]
    refine ⟨z, hfz, hz_cnt, ?_⟩
    -- Every `u`-sensitive coordinate of `x` is also `u`-sensitive for `z`.
    have hsub_coords : uSensitiveCoords f x ⊆ uSensitiveCoords f z := by
      intro i hi
      have hsens := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hij : i = j
      · subst hij
        refine ⟨.false, ?_⟩
        have hdef : hazardFreeExt f (Function.update z i .false) =
            .ofBool (f (Function.update u0 i false)) := by
          have heq : Function.update z i .false = ofBitString (Function.update u0 i false) := by
            funext k
            by_cases hki : k = i
            · subst hki; simp [z, ofBitString_apply]
            · simp [z, ofBitString_apply, hki]
          rw [heq, hazardFreeExt_ofBitString]
        rw [hdef, hfz]
        exact Cslib.Logic.Kleene.Value.ofBool_ne_unknown _
      · -- `z i` is definite (`ofBool (u0 i)`).
        obtain ⟨v, hv⟩ := hsens
        have hzi : z i = .ofBool (u0 i) := by simp [z, hij]
        -- Setting `x i` to `v` changes `f̃(x) = u` to a definite value `b`.
        have hxv_ne_u : hazardFreeExt f (Function.update x i v) ≠ .unknown := by
          intro hu; exact hv (hu.trans hx.symm)
        -- Then `v` must be definite and opposite to `z i`!
        have hv_def : v = .ofBool (!u0 i) := by
          have hnot_le : ¬ Cslib.Logic.Kleene.Value.InfoLE v (z i) := by
            intro hle_vz
            have hle' : InfoLEVec (Function.update x i v) z := fun k => by
              by_cases hki : k = i
              · subst hki; simp [hle_vz]
              · simp [hki, hzx k]
            have hmono := hazardFreeExt_mono f hle'
            rw [hfz, Cslib.Logic.Kleene.Value.infoLE_unknown_iff] at hmono
            exact hxv_ne_u hmono
          rw [hzi] at hnot_le
          cases hv_c : v with
          | unknown =>
            rw [hv_c] at hnot_le
            exact absurd (Cslib.Logic.Kleene.Value.unknown_infoLE _) hnot_le
          | false =>
            cases hu0i : u0 i with
            | false => simp [hv_c, hu0i] at hnot_le
            | true => rfl
          | true =>
            cases hu0i : u0 i with
            | false => rfl
            | true => simp [hv_c, hu0i] at hnot_le
        refine ⟨.ofBool (!u0 i), ?_⟩
        have hle' : InfoLEVec (Function.update x i v) (Function.update z i (.ofBool (!u0 i))) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [hv_def, Cslib.Logic.Kleene.Value.InfoLE.refl]
          · simp [hki, hzx k]
        have hmono := hazardFreeExt_mono f hle'
        rw [hfz]
        intro hEq
        rw [hEq, Cslib.Logic.Kleene.Value.infoLE_unknown_iff] at hmono
        exact hxv_ne_u hmono
    exact Finset.card_le_card hsub_coords

/-- **Lemma 3.7 (`lem:usen-sen`) of `arXiv:2507.00148`**: `s_u^(u)(f) ≤ 2 * s(f) - 1`. -/
theorem lem_usen_sen {n : ℕ} (f : Cslib.BooleanFunction n) :
    uSensitivityFor f .unknown ≤ 2 * Cslib.BitString.sensitivity f - 1 := by
  refine Finset.sup_le fun x hx => ?_
  have hfx : hazardFreeExt f x = .unknown := (Finset.mem_filter.mp hx).2
  obtain ⟨y, hfy, hycnt, hle⟩ := (thm_senstr f).2.2 x hfx
  -- `y` has exactly one `unknown` coordinate `j₀`.
  have hne : (Finset.univ.filter fun i : Fin n => y i = .unknown).Nonempty :=
    Finset.card_pos.mp (by rw [← unknownCount_eq_card, hycnt]; exact Nat.zero_lt_one)
  obtain ⟨j₀, hj₀⟩ := hne
  have hset : (Finset.univ.filter fun i : Fin n => y i = .unknown) = {j₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, fun k hk => by
      by_contra hne'
      have hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => y i = .unknown).card :=
        Finset.one_lt_card.mpr ⟨j₀, hj₀, k, hk, fun h => hne' h.symm⟩
      rw [← unknownCount_eq_card, hycnt] at hcard; omega⟩
  have hyj0 : y j₀ = .unknown := (Finset.mem_filter.mp hj₀).2
  have hyne : ∀ i, i ≠ j₀ → y i ≠ .unknown := fun i hi h => by
    have : i ∈ ({j₀} : Finset (Fin n)) := by
      rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact hi (Finset.mem_singleton.mp this)
  -- The two resolutions `v, w` of `y` differ only at `j₀` and satisfy `f v ≠ f w`.
  let v : Cslib.BitString n := fun i => (y i).toOption.getD false
  let w : Cslib.BitString n := Function.update v j₀ (!v j₀)
  have hvy : y = Function.update (ofBitString v) j₀ .unknown := by
    funext i
    by_cases hij : i = j₀
    · subst hij; simp [hyj0]
    · simp only [Function.update_of_ne hij, ofBitString_apply, v]
      cases hyi : y i with
      | unknown => exact absurd hyi (hyne i hij)
      | false => rfl
      | true => rfl
  have hres : resolutions y = {v, w} := by
    ext z
    simp only [mem_resolutions_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hother : ∀ i, i ≠ j₀ → z i = v i := fun i hij => by
        cases hyi : y i with
        | unknown => exact absurd hyi (hyne i hij)
        | false =>
          have := hz i false hyi; simp [v, hyi, this]
        | true =>
          have := hz i true hyi; simp [v, hyi, this]
      cases hzj : z j₀ with
      | false =>
        cases hvj : v j₀ with
        | false => left; funext i; by_cases hij : i = j₀ <;> simp_all
        | true => right; funext i; by_cases hij : i = j₀ <;> simp_all [w]
      | true =>
        cases hvj : v j₀ with
        | false => right; funext i; by_cases hij : i = j₀ <;> simp_all [w]
        | true => left; funext i; by_cases hij : i = j₀ <;> simp_all
    · rintro (rfl | rfl) i b hyi
      · by_cases hij : i = j₀
        · subst hij; rw [hyj0] at hyi
          exact absurd hyi (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
        · simp [v, hyi]
      · by_cases hij : i = j₀
        · subst hij; rw [hyj0] at hyi
          exact absurd hyi (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
        · simp [w, v, hij, hyi]
  have hfvw : f v ≠ f w := by
    obtain ⟨⟨z0, hz0, hfz0⟩, ⟨z1, hz1, hfz1⟩⟩ := (hazardFreeExt_eq_unknown_iff f y).mp hfy
    rw [hres] at hz0 hz1
    rcases Finset.mem_insert.mp hz0 with rfl | hz0'
    · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rw [hfz0] at hfz1; exact absurd hfz1 (by decide)
      · rw [Finset.mem_singleton.mp hz1'] at hfz1; rw [hfz0, hfz1]; decide
    · rw [Finset.mem_singleton.mp hz0'] at hfz0
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rw [hfz0, hfz1]; decide
      · rw [Finset.mem_singleton.mp hz1'] at hfz1; rw [hfz0] at hfz1; exact absurd hfz1 (by decide)
  -- Show `uSensitiveCoords f y ⊆ sensitiveCoords f v ∪ sensitiveCoords f w` and `j₀` lies in both!
  have hsub : uSensitiveCoords f y ⊆
      Cslib.BitString.sensitiveCoords f v ∪ Cslib.BitString.sensitiveCoords f w := by
    intro i hi
    have hsens := (Finset.mem_filter.mp hi).2
    by_cases hij : i = j₀
    · subst hij
      refine Finset.mem_union_left _ (Cslib.BitString.mem_sensitiveCoords.mpr ?_)
      exact hfvw.symm
    · obtain ⟨u, hu⟩ := hsens
      -- `y i` is definite; changing `y i` to `u` gives a definite value `b`.
      have huy_ne : hazardFreeExt f (Function.update y i u) ≠ .unknown := fun h =>
        hu (h.trans hfy.symm)
      -- Moreover, `u` must be `ofBool (!v i)`, because `y i = ofBool (v i)` and `.unknown`
      -- gives `y' ⊑ y` which is still `.unknown` (actually `y' ⊑ y` forces `f̃(y') = .unknown`!).
      have hu_eq : u = .ofBool (!v i) := by
        cases huc : u with
        | unknown =>
          exfalso
          have hle' : InfoLEVec (Function.update y i .unknown) y := fun k => by
            by_cases hki : k = i
            · subst hki; simp
            · simp [hki, Cslib.Logic.Kleene.Value.InfoLE.refl]
          have hmono := hazardFreeExt_mono f hle'
          rw [hfy, Cslib.Logic.Kleene.Value.infoLE_unknown_iff] at hmono
          exact huy_ne (huc ▸ hmono)
        | false =>
          cases hvi : v i with
          | false =>
            exfalso
            have hyi : y i = .false := by
              rw [hvy, Function.update_of_ne hij, ofBitString_apply, hvi]; rfl
            have heq : Function.update y i .false = y := by
              funext k; by_cases hki : k = i <;> simp_all
            exact hu (by rw [huc, heq])
          | true => rfl
        | true =>
          cases hvi : v i with
          | false => rfl
          | true =>
            exfalso
            have hyi : y i = .true := by
              rw [hvy, Function.update_of_ne hij, ofBitString_apply, hvi]; rfl
            have heq : Function.update y i .true = y := by
              funext k; by_cases hki : k = i <;> simp_all
            exact hu (by rw [huc, heq])
      have hv' : Function.update v i (!v i) ∈ resolutions (Function.update y i u) := by
        rw [mem_resolutions_iff]
        intro k c hk
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self, hu_eq, Cslib.Logic.Kleene.Value.ofBool_inj] at hk
          simp [hk]
        · rw [Function.update_of_ne hki] at hk ⊢
          by_cases hkj : k = j₀
          · subst hkj; rw [hyj0] at hk
            exact absurd hk (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
          · rw [hvy, Function.update_of_ne hkj, ofBitString_apply,
              Cslib.Logic.Kleene.Value.ofBool_inj] at hk
            exact hk
      have hw' : Function.update w i (!w i) ∈ resolutions (Function.update y i u) := by
        rw [mem_resolutions_iff]
        intro k c hk
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self, hu_eq, Cslib.Logic.Kleene.Value.ofBool_inj] at hk
          simp [w, hij, hk]
        · rw [Function.update_of_ne hki] at hk ⊢
          by_cases hkj : k = j₀
          · subst hkj; rw [hyj0] at hk
            exact absurd hk (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
          · rw [hvy, Function.update_of_ne hkj, ofBitString_apply,
              Cslib.Logic.Kleene.Value.ofBool_inj] at hk
            simp [w, hkj, hk]
      cases hval : hazardFreeExt f (Function.update y i u) with
      | unknown => exact absurd hval huy_ne
      | false =>
        have hfv' : f (Function.update v i (!v i)) = false :=
          hazardFreeExt_eq_of_mem_resolutions hval hv'
        have hfw' : f (Function.update w i (!w i)) = false :=
          hazardFreeExt_eq_of_mem_resolutions hval hw'
        cases hfv : f v with
        | true =>
          refine Finset.mem_union_left _ (Cslib.BitString.mem_sensitiveCoords.mpr ?_)
          rw [cslib_isSensitiveCoord_iff, hfv', hfv]; decide
        | false =>
          have hfw : f w = true :=
            Bool.eq_true_of_not_eq_false fun h => hfvw (hfv.trans h.symm)
          refine Finset.mem_union_right _ (Cslib.BitString.mem_sensitiveCoords.mpr ?_)
          rw [cslib_isSensitiveCoord_iff, hfw', hfw]; decide
      | true =>
        have hfv' : f (Function.update v i (!v i)) = true :=
          hazardFreeExt_eq_of_mem_resolutions hval hv'
        have hfw' : f (Function.update w i (!w i)) = true :=
          hazardFreeExt_eq_of_mem_resolutions hval hw'
        cases hfv : f v with
        | false =>
          refine Finset.mem_union_left _ (Cslib.BitString.mem_sensitiveCoords.mpr ?_)
          rw [cslib_isSensitiveCoord_iff, hfv', hfv]; decide
        | true =>
          have hfw : f w = false :=
            Bool.eq_false_of_not_eq_true fun h => hfvw (hfv.trans h.symm)
          refine Finset.mem_union_right _ (Cslib.BitString.mem_sensitiveCoords.mpr ?_)
          rw [cslib_isSensitiveCoord_iff, hfw', hfw]; decide
  have hj0_v : j₀ ∈ Cslib.BitString.sensitiveCoords f v :=
    Cslib.BitString.mem_sensitiveCoords.mpr hfvw.symm
  have hj0_w : j₀ ∈ Cslib.BitString.sensitiveCoords f w := by
    refine Cslib.BitString.mem_sensitiveCoords.mpr ?_
    have hww : Function.update w j₀ (!w j₀) = v := by
      funext i
      by_cases hij : i = j₀
      · subst hij; simp [w]
      · simp [w, hij]
    rw [cslib_isSensitiveCoord_iff, hww]
    exact hfvw
  have hinter : 1 ≤ (Cslib.BitString.sensitiveCoords f v ∩
      Cslib.BitString.sensitiveCoords f w).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_inter.mpr ⟨hj0_v, hj0_w⟩⟩
  have hunion := Finset.card_union_add_card_inter (Cslib.BitString.sensitiveCoords f v)
    (Cslib.BitString.sensitiveCoords f w)
  have hle_y : uSensitivityAt f y ≤
      (Cslib.BitString.sensitiveCoords f v).card +
        (Cslib.BitString.sensitiveCoords f w).card - 1 := by
    have h1 : uSensitivityAt f y ≤ _ := Finset.card_le_card hsub
    omega
  have hsv : (Cslib.BitString.sensitiveCoords f v).card ≤ Cslib.BitString.sensitivity f :=
    Cslib.BitString.sensitivityAt_le_sensitivity f v
  have hsw : (Cslib.BitString.sensitiveCoords f w).card ≤ Cslib.BitString.sensitivity f :=
    Cslib.BitString.sensitivityAt_le_sensitivity f w
  omega

/-- **Theorem 3.8 (`thm:ccstr`) of `arXiv:2507.00148`**:
`cc_u^(1)(f) = k₁` (maximized at a prime implicant) and `cc_u^(0)(f) = k₂` (maximized at a
prime implicate). -/
theorem thm_ccstr {n : ℕ} (f : Cslib.BooleanFunction n) :
    uCertificateComplexityFor f .true = maxPrimeImplicantSize f ∧
      uCertificateComplexityFor f .false = maxPrimeImplicateSize f ∧
      (∀ x : K3String n, hazardFreeExt f x = .true →
        ∃ p, IsPrimeImplicant f p ∧
          uCertificateComplexityAt f x ≤ uCertificateComplexityAt f (ofPartial p)) ∧
      (∀ x : K3String n, hazardFreeExt f x = .false →
        ∃ p, IsPrimeImplicate f p ∧
          uCertificateComplexityAt f x ≤ uCertificateComplexityAt f (ofPartial p)) := by
  have h1_le : uCertificateComplexityFor f .true ≤ maxPrimeImplicantSize f := by
    refine Finset.sup_le fun x hx => ?_
    have hfx : hazardFreeExt f x = .true := (Finset.mem_filter.mp hx).2
    have himp : IsImplicant f (toPartial x) := by
      rw [isImplicant_iff_hazardFreeExt, ofPartial_toPartial]; exact hfx
    obtain ⟨p, hp, hsub⟩ := exists_primeImplicant_sub himp
    have hcert : IsUCertificate f x (Cslib.QueryComplexity.support p) := fun y hy => by
      rw [hfx, hazardFreeExt_eq_true_iff]
      intro z hz
      apply hp.1 z
      intro i c hpi
      have hip : i ∈ Cslib.QueryComplexity.support p := by
        rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
      have hyi : y i = .ofBool c := by
        rw [hy i hip]
        exact Cslib.Logic.Kleene.Value.toOption_eq_some_iff.mp (hsub i c hpi)
      exact mem_resolutions_iff.mp hz i c hyi
    exact (uCertificateComplexityAt_le hcert).trans
      (Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicants.mpr hp))
  have h0_le : uCertificateComplexityFor f .false ≤ maxPrimeImplicateSize f := by
    refine Finset.sup_le fun x hx => ?_
    have hfx : hazardFreeExt f x = .false := (Finset.mem_filter.mp hx).2
    have himp : IsImplicate f (toPartial x) := by
      rw [isImplicate_iff_hazardFreeExt, ofPartial_toPartial]; exact hfx
    obtain ⟨p, hp, hsub⟩ := exists_primeImplicate_sub himp
    have hcert : IsUCertificate f x (Cslib.QueryComplexity.support p) := fun y hy => by
      rw [hfx, hazardFreeExt_eq_false_iff]
      intro z hz
      apply hp.1 z
      intro i c hpi
      have hip : i ∈ Cslib.QueryComplexity.support p := by
        rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
      have hyi : y i = .ofBool c := by
        rw [hy i hip]
        exact Cslib.Logic.Kleene.Value.toOption_eq_some_iff.mp (hsub i c hpi)
      exact mem_resolutions_iff.mp hz i c hyi
    exact (uCertificateComplexityAt_le hcert).trans
      (Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicates.mpr hp))
  have h1_ge : maxPrimeImplicantSize f ≤ uCertificateComplexityFor f .true := by
    refine Finset.sup_le fun p hp => ?_
    have hprime := mem_primeImplicants.mp hp
    have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicant hprime hi⟩
    have hle1 : Cslib.QueryComplexity.size p ≤ uSensitivityAt f (ofPartial p) :=
      Finset.card_le_card hsub
    have hle2 : uSensitivityAt f (ofPartial p) ≤ uCertificateComplexityAt f (ofPartial p) :=
      (uSensitivityAt_le_uBlockSensitivityAt f _).trans
        (uBlockSensitivityAt_le_uCertificateComplexityAt f _)
    exact (hle1.trans hle2).trans (Finset.le_sup (f := uCertificateComplexityAt f)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isImplicant_iff_hazardFreeExt.mp hprime.1⟩))
  have h0_ge : maxPrimeImplicateSize f ≤ uCertificateComplexityFor f .false := by
    refine Finset.sup_le fun p hp => ?_
    have hprime := mem_primeImplicates.mp hp
    have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicate hprime hi⟩
    have hle1 : Cslib.QueryComplexity.size p ≤ uSensitivityAt f (ofPartial p) :=
      Finset.card_le_card hsub
    have hle2 : uSensitivityAt f (ofPartial p) ≤ uCertificateComplexityAt f (ofPartial p) :=
      (uSensitivityAt_le_uBlockSensitivityAt f _).trans
        (uBlockSensitivityAt_le_uCertificateComplexityAt f _)
    exact (hle1.trans hle2).trans (Finset.le_sup (f := uCertificateComplexityAt f)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isImplicate_iff_hazardFreeExt.mp hprime.1⟩))
  have h1_eq : uCertificateComplexityFor f .true = maxPrimeImplicantSize f :=
    le_antisymm h1_le h1_ge
  have h0_eq : uCertificateComplexityFor f .false = maxPrimeImplicateSize f :=
    le_antisymm h0_le h0_ge
  refine ⟨h1_eq, h0_eq, ?_, ?_⟩
  · intro x hx
    have hle : uCertificateComplexityAt f x ≤ maxPrimeImplicantSize f :=
      (Finset.le_sup (f := uCertificateComplexityAt f)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).trans h1_le
    by_cases hne : (primeImplicants f).Nonempty
    · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (primeImplicants f)
        Cslib.QueryComplexity.size hne
      have hp' := mem_primeImplicants.mp hp
      have hpsize : maxPrimeImplicantSize f = Cslib.QueryComplexity.size p :=
        le_antisymm (Finset.sup_le fun q hq => hmax q hq)
          (Finset.le_sup (f := Cslib.QueryComplexity.size) hp)
      have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicant hp' hi⟩
      exact ⟨p, hp', hle.trans (hpsize.le.trans ((Finset.card_le_card hsub).trans
        ((uSensitivityAt_le_uBlockSensitivityAt f _).trans
          (uBlockSensitivityAt_le_uCertificateComplexityAt f _))))⟩
    · -- Impossible since `f̃(x) = true` implies a prime implicant exists!
      exfalso
      have himp : IsImplicant f (toPartial x) := by
        rw [isImplicant_iff_hazardFreeExt, ofPartial_toPartial]; exact hx
      obtain ⟨p, hp, _⟩ := exists_primeImplicant_sub himp
      exact hne ⟨p, mem_primeImplicants.mpr hp⟩
  · intro x hx
    have hle : uCertificateComplexityAt f x ≤ maxPrimeImplicateSize f :=
      (Finset.le_sup (f := uCertificateComplexityAt f)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).trans h0_le
    by_cases hne : (primeImplicates f).Nonempty
    · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (primeImplicates f)
        Cslib.QueryComplexity.size hne
      have hp' := mem_primeImplicates.mp hp
      have hpsize : maxPrimeImplicateSize f = Cslib.QueryComplexity.size p :=
        le_antisymm (Finset.sup_le fun q hq => hmax q hq)
          (Finset.le_sup (f := Cslib.QueryComplexity.size) hp)
      have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicate hp' hi⟩
      exact ⟨p, hp', hle.trans (hpsize.le.trans ((Finset.card_le_card hsub).trans
        ((uSensitivityAt_le_uBlockSensitivityAt f _).trans
          (uBlockSensitivityAt_le_uCertificateComplexityAt f _))))⟩
    · exfalso
      have himp : IsImplicate f (toPartial x) := by
        rw [isImplicate_iff_hazardFreeExt, ofPartial_toPartial]; exact hx
      obtain ⟨p, hp, _⟩ := exists_primeImplicate_sub himp
      exact hne ⟨p, mem_primeImplicates.mpr hp⟩

/-! ### Tightness for `MAJ_{2n+1}` (Section 3.2) -/

/-- For `MAJ_{2n+1}`, `s(MAJ) = n + 1`, `s_u^(0)(MAJ) = s_u^(1)(MAJ) = n + 1`, and
`s_u^(u)(MAJ) = 2n + 1`, witnessing tightness of Lemma 3.7 and Theorem 3.8. -/
theorem majFun_sensitivity_bounds (n : ℕ) :
    Cslib.BitString.sensitivity (majFun n) = n + 1 ∧
      uSensitivityFor (majFun n) .false = n + 1 ∧
      uSensitivityFor (majFun n) .true = n + 1 ∧
      uSensitivityFor (majFun n) .unknown = 2 * n + 1 := by
  have hcard_split : ∀ (z : Cslib.BitString (2 * n + 1)),
      (Finset.univ.filter fun i => z i = true).card +
        (Finset.univ.filter fun i => z i = false).card = 2 * n + 1 := fun z => by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin (2 * n + 1) =>
      z i = true)
    have hnot : (Finset.univ.filter fun i : Fin (2 * n + 1) => ¬ z i = true) =
        Finset.univ.filter fun i => z i = false := by
      ext i; cases z i <;> simp
    rw [hnot, Finset.card_univ, Fintype.card_fin] at h
    exact h
  -- First, `s_u^(1) = n + 1` and `s_u^(0) = n + 1`.
  have hmaj_true : ∀ x : K3String (2 * n + 1), hazardFreeExt (majFun n) x = .true ↔
      n + 1 ≤ (Finset.univ.filter fun i => x i = .true).card := by
    intro x
    rw [hazardFreeExt_eq_true_iff]
    constructor
    · intro h
      let y : Cslib.BitString (2 * n + 1) := fun i => match x i with
        | .true => true
        | _ => false
      have hy : y ∈ resolutions x := mem_resolutions_iff.mpr fun i b hb => by
        cases b <;> simp [y, hb]
      have hfy := h y hy
      simp only [majFun_apply, decide_eq_true_eq] at hfy
      have heq : (Finset.univ.filter fun i => y i = true) =
          Finset.univ.filter fun i => x i = .true := by
        ext i; cases hx : x i <;> simp [y, hx]
      rwa [← heq]
    · intro h y hy
      simp only [majFun_apply, decide_eq_true_eq]
      refine h.trans (Finset.card_le_card fun i hi => ?_)
      have hxi : x i = .true := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_resolutions_iff.mp hy i true hxi⟩
  have hmaj_false : ∀ x : K3String (2 * n + 1), hazardFreeExt (majFun n) x = .false ↔
      n + 1 ≤ (Finset.univ.filter fun i => x i = .false).card := by
    intro x
    rw [hazardFreeExt_eq_false_iff]
    constructor
    · intro h
      let y : Cslib.BitString (2 * n + 1) := fun i => match x i with
        | .false => false
        | _ => true
      have hy : y ∈ resolutions x := mem_resolutions_iff.mpr fun i b hb => by
        cases b <;> simp [y, hb]
      have hfy := h y hy
      simp only [majFun_apply, decide_eq_false_iff_not, not_le] at hfy
      have hsp := hcard_split y
      have heq : (Finset.univ.filter fun i => y i = false) =
          Finset.univ.filter fun i => x i = .false := by
        ext i; cases hx : x i <;> simp [y, hx]
      rw [← heq]; omega
    · intro h y hy
      simp only [majFun_apply, decide_eq_false_iff_not, not_le]
      have hsp := hcard_split y
      have hle : n + 1 ≤ (Finset.univ.filter fun i => y i = false).card :=
        h.trans (Finset.card_le_card fun i hi => by
          have hxi : x i = .false := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_resolutions_iff.mp hy i false hxi⟩)
      omega
  -- Boolean sensitivity `s(majFun n) = n + 1`.
  have hs_le : Cslib.BitString.sensitivity (majFun n) ≤ n + 1 := by
    refine Finset.sup_le fun y _ => ?_
    have hsp := hcard_split y
    by_cases hmaj : n + 1 ≤ (Finset.univ.filter fun i => y i = true).card
    · have hsub : Cslib.BitString.sensitiveCoords (majFun n) y ⊆
          Finset.univ.filter fun i => y i = true := by
        intro i hi
        have hs := Cslib.BitString.mem_sensitiveCoords.mp hi
        by_contra hnot
        have hyi : y i = false := by
          cases h : y i <;> simp_all
        have hupd : (Finset.univ.filter fun j => Function.update y i (!y i) j = true).card =
            (Finset.univ.filter fun j => y j = true).card + 1 := by
          have heq : (Finset.univ.filter fun j => Function.update y i (!y i) j = true) =
              insert i (Finset.univ.filter fun j => y j = true) := by
            ext j; by_cases hji : j = i <;> simp [hji, hyi]
          rw [heq, Finset.card_insert_of_notMem (by simp [hyi])]
        have h1 : majFun n y = true := by simp [majFun_apply, hmaj]
        have h2 : majFun n (Function.update y i (!y i)) = true := by
          simp only [majFun_apply, decide_eq_true_eq]; omega
        exact hs (h2.trans h1.symm)
      by_cases hgt : n + 1 < (Finset.univ.filter fun i => y i = true).card
      · -- Every sensitive coord must be `true`, and flipping one still leaves `≥ n + 1` trues!
        have hem : Cslib.BitString.sensitiveCoords (majFun n) y = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hyi : y i = true := (Finset.mem_filter.mp (hsub hi)).2
          have hupd : (Finset.univ.filter fun j => Function.update y i (!y i) j = true).card =
              (Finset.univ.filter fun j => y j = true).card - 1 := by
            have heq : (Finset.univ.filter fun j => Function.update y i (!y i) j = true) =
                (Finset.univ.filter fun j => y j = true).erase i := by
              ext j; by_cases hji : j = i <;> simp [hji, hyi]
            rw [heq, Finset.card_erase_of_mem (by simp [hyi])]
          have h1 : majFun n y = true := by simp [majFun_apply, hmaj]
          have h2 : majFun n (Function.update y i (!y i)) = true := by
            simp only [majFun_apply, decide_eq_true_eq]; omega
          exact (Cslib.BitString.mem_sensitiveCoords.mp hi) (h2.trans h1.symm)
        simp [cslib_sensitivityAt_eq_card, hem]
      · have heq : (Finset.univ.filter fun i => y i = true).card = n + 1 := by omega
        exact (Finset.card_le_card hsub).trans heq.le
    · have hfal : n + 1 ≤ (Finset.univ.filter fun i => y i = false).card := by omega
      have hsub : Cslib.BitString.sensitiveCoords (majFun n) y ⊆
          Finset.univ.filter fun i => y i = false := by
        intro i hi
        have hs := Cslib.BitString.mem_sensitiveCoords.mp hi
        by_contra hnot
        have hyi : y i = true := by cases h : y i <;> simp_all
        have hupd : (Finset.univ.filter fun j => Function.update y i (!y i) j = true).card =
            (Finset.univ.filter fun j => y j = true).card - 1 := by
          have heq : (Finset.univ.filter fun j => Function.update y i (!y i) j = true) =
              (Finset.univ.filter fun j => y j = true).erase i := by
            ext j; by_cases hji : j = i <;> simp [hji, hyi]
          rw [heq, Finset.card_erase_of_mem (by simp [hyi])]
        have h1 : majFun n y = false := by simp [majFun_apply, hmaj]
        have h2 : majFun n (Function.update y i (!y i)) = false := by
          simp only [majFun_apply, decide_eq_false_iff_not]; omega
        exact hs (h2.trans h1.symm)
      by_cases hgt : n + 1 < (Finset.univ.filter fun i => y i = false).card
      · have hem : Cslib.BitString.sensitiveCoords (majFun n) y = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hyi : y i = false := (Finset.mem_filter.mp (hsub hi)).2
          have hupd : (Finset.univ.filter fun j => Function.update y i (!y i) j = true).card =
              (Finset.univ.filter fun j => y j = true).card + 1 := by
            have heq : (Finset.univ.filter fun j => Function.update y i (!y i) j = true) =
                insert i (Finset.univ.filter fun j => y j = true) := by
              ext j; by_cases hji : j = i <;> simp [hji, hyi]
            rw [heq, Finset.card_insert_of_notMem (by simp [hyi])]
          have h1 : majFun n y = false := by simp [majFun_apply, hmaj]
          have h2 : majFun n (Function.update y i (!y i)) = false := by
            simp only [majFun_apply, decide_eq_false_iff_not]; omega
          exact (Cslib.BitString.mem_sensitiveCoords.mp hi) (h2.trans h1.symm)
        simp [cslib_sensitivityAt_eq_card, hem]
      · have heq : (Finset.univ.filter fun i => y i = false).card = n + 1 := by omega
        exact (Finset.card_le_card hsub).trans heq.le
  -- Witness for `s(majFun n) ≥ n + 1`: `n + 1` ones followed by `n` zeros.
  let y1 : Cslib.BitString (2 * n + 1) := fun i => decide (i.val < n + 1)
  have hy1_card : (Finset.univ.filter fun i : Fin (2 * n + 1) => y1 i = true).card = n + 1 := by
    rw [← Finset.card_range (n + 1)]
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (by simpa [y1] using (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_range.mp hk; simp [y1]; omega⟩, rfl⟩)
  have hs_ge : n + 1 ≤ Cslib.BitString.sensitivity (majFun n) := by
    rw [← hy1_card]
    refine Cslib.BitString.card_le_sensitivity_of_forall_isSensitiveCoord (x := y1) fun i hi => ?_
    have hy1i : y1 i = true := (Finset.mem_filter.mp hi).2
    have hupd : (Finset.univ.filter fun j => Function.update y1 i (!y1 i) j = true).card = n := by
      have heq : (Finset.univ.filter fun j => Function.update y1 i (!y1 i) j = true) =
          (Finset.univ.filter fun j => y1 j = true).erase i := by
        ext j; by_cases hji : j = i <;> simp [hji, hy1i]
      rw [heq, Finset.card_erase_of_mem hi, hy1_card]; omega
    rw [cslib_isSensitiveCoord_iff]
    simp [majFun_apply, hy1_card, hupd]
  have hs_eq : Cslib.BitString.sensitivity (majFun n) = n + 1 := le_antisymm hs_le hs_ge
  -- Witness for `s_u^(u)(majFun n) = 2 * n + 1`: `n` zeros, 1 `u`, `n` ones.
  let xu : K3String (2 * n + 1) := fun i =>
    if i.val < n then .false else if i.val = n then .unknown else .true
  have hxu_0 : (Finset.univ.filter fun i : Fin (2 * n + 1) => xu i = .false).card = n := by
    refine (Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (by
        have h := (Finset.mem_filter.mp hi).2; simp only [xu] at h
        split_ifs at h with h1 h2; exact h1))
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [xu, Finset.mem_range.mp hk]⟩,
        rfl⟩)).trans (Finset.card_range n)
  have hxu_1 : (Finset.univ.filter fun i : Fin (2 * n + 1) => xu i = .true).card = n := by
    refine (Finset.card_bij (fun i _ => i.val - (n + 1))
      (fun i hi => Finset.mem_range.mpr (by
        have h := (Finset.mem_filter.mp hi).2; simp only [xu] at h
        split_ifs at h with h1 h2; omega))
      (fun a ha b hb h => Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        simp only [xu] at ha' hb'
        split_ifs at ha' with ha1 ha2
        split_ifs at hb' with hb1 hb2
        omega))
      (fun k hk => ⟨⟨k + n + 1, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hk' := Finset.mem_range.mp hk
          have h1 : ¬ (k + n + 1 < n) := by omega
          have h2 : ¬ (k + n + 1 = n) := by omega
          simp [xu, h1, h2]⟩,
        by dsimp; omega⟩)).trans (Finset.card_range n)
  have hxu_val : hazardFreeExt (majFun n) xu = .unknown := by
    cases h : hazardFreeExt (majFun n) xu with
    | unknown => rfl
    | false => rw [hmaj_false, hxu_0] at h; omega
    | true => rw [hmaj_true, hxu_1] at h; omega
  have hxu_sens : uSensitivityAt (majFun n) xu = 2 * n + 1 := by
    have hall : uSensitiveCoords (majFun n) xu = Finset.univ := by
      ext i
      simp only [uSensitiveCoords_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : i.val < n
      · refine ⟨.true, ?_⟩
        rw [hxu_val]
        have hcard : (Finset.univ.filter fun j => Function.update xu i .true j = .true).card =
            n + 1 := by
          have heq : (Finset.univ.filter fun j => Function.update xu i .true j = .true) =
              insert i (Finset.univ.filter fun j => xu j = .true) := by
            ext j; by_cases hji : j = i <;> simp [hji, xu, h1]
          rw [heq, Finset.card_insert_of_notMem (by simp [xu, h1]), hxu_1]
        rw [(hmaj_true _).mpr (by omega)]
        decide
      · by_cases h2 : i.val = n
        · refine ⟨.true, ?_⟩
          rw [hxu_val]
          have hcard : (Finset.univ.filter fun j => Function.update xu i .true j = .true).card =
              n + 1 := by
            have heq : (Finset.univ.filter fun j => Function.update xu i .true j = .true) =
                insert i (Finset.univ.filter fun j => xu j = .true) := by
              ext j; by_cases hji : j = i <;> simp [hji, xu, h2]
            rw [heq, Finset.card_insert_of_notMem (by simp [xu, h2]), hxu_1]
          rw [(hmaj_true _).mpr (by omega)]
          decide
        · refine ⟨.false, ?_⟩
          rw [hxu_val]
          have hcard : (Finset.univ.filter fun j => Function.update xu i .false j = .false).card =
              n + 1 := by
            have heq : (Finset.univ.filter fun j => Function.update xu i .false j = .false) =
                insert i (Finset.univ.filter fun j => xu j = .false) := by
              ext j; by_cases hji : j = i <;> simp [hji, xu, h1, h2]
            rw [heq, Finset.card_insert_of_notMem (by simp [xu, h1, h2]), hxu_0]
          rw [(hmaj_false _).mpr (by omega)]
          decide
    rw [uSensitivityAt_eq_card, hall, Finset.card_univ, Fintype.card_fin]
  have hsu_eq : uSensitivityFor (majFun n) .unknown = 2 * n + 1 := by
    refine le_antisymm ?_ ?_
    · exact (lem_usen_sen (majFun n)).trans (by rw [hs_eq]; omega)
    · exact le_trans (le_of_eq hxu_sens.symm)
        (Finset.le_sup (f := uSensitivityAt (majFun n))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu_val⟩))
  -- Finally `s_u^(0) = n + 1` and `s_u^(1) = n + 1`.
  have hs0_le : uSensitivityFor (majFun n) .false ≤ n + 1 := by
    refine Finset.sup_le fun x hx => ?_
    have hfx : hazardFreeExt (majFun n) x = .false := (Finset.mem_filter.mp hx).2
    have h0card := (hmaj_false x).mp hfx
    by_cases hgt : n + 1 < (Finset.univ.filter fun i => x i = .false).card
    · have hem : uSensitiveCoords (majFun n) x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        have hupd : n + 1 ≤ (Finset.univ.filter fun j =>
            Function.update x i v j = .false).card := by
          have hsub : (Finset.univ.filter fun j => x j = .false).erase i ⊆
              Finset.univ.filter fun j => Function.update x i v j = .false := by
            intro j hj
            have ⟨hji, hjf⟩ := Finset.mem_erase.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Function.update_of_ne hji]; exact (Finset.mem_filter.mp hjf).2⟩
          have hcard_er' : (Finset.univ.filter fun j => x j = .false).card - 1 ≤
              ((Finset.univ.filter fun j => x j = .false).erase i).card :=
            Finset.pred_card_le_card_erase
          have := Finset.card_le_card hsub
          omega
        exact hv (((hmaj_false _).mpr hupd).trans hfx.symm)
      simp [uSensitivityAt_eq_card, hem]
    · have heq : (Finset.univ.filter fun i => x i = .false).card = n + 1 := by omega
      have hsub : uSensitiveCoords (majFun n) x ⊆ Finset.univ.filter fun i => x i = .false := by
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        by_contra hnot
        have hxi : x i ≠ .false := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hupd : n + 1 ≤ (Finset.univ.filter fun j =>
            Function.update x i v j = .false).card := by
          refine h0card.trans (Finset.card_le_card fun j hj => ?_)
          have hjf : x j = .false := (Finset.mem_filter.mp hj).2
          have hji : j ≠ i := fun h => hxi (h ▸ hjf)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Function.update_of_ne hji]⟩
        exact hv (((hmaj_false _).mpr hupd).trans hfx.symm)
      exact (Finset.card_le_card hsub).trans heq.le
  have hs1_le : uSensitivityFor (majFun n) .true ≤ n + 1 := by
    refine Finset.sup_le fun x hx => ?_
    have hfx : hazardFreeExt (majFun n) x = .true := (Finset.mem_filter.mp hx).2
    have h1card := (hmaj_true x).mp hfx
    by_cases hgt : n + 1 < (Finset.univ.filter fun i => x i = .true).card
    · have hem : uSensitiveCoords (majFun n) x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        have hupd : n + 1 ≤ (Finset.univ.filter fun j =>
            Function.update x i v j = .true).card := by
          have hsub : (Finset.univ.filter fun j => x j = .true).erase i ⊆
              Finset.univ.filter fun j => Function.update x i v j = .true := by
            intro j hj
            have ⟨hji, hjf⟩ := Finset.mem_erase.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Function.update_of_ne hji]; exact (Finset.mem_filter.mp hjf).2⟩
          have hcard_er' : (Finset.univ.filter fun j => x j = .true).card - 1 ≤
              ((Finset.univ.filter fun j => x j = .true).erase i).card :=
            Finset.pred_card_le_card_erase
          have := Finset.card_le_card hsub
          omega
        exact hv (((hmaj_true _).mpr hupd).trans hfx.symm)
      simp [uSensitivityAt_eq_card, hem]
    · have heq : (Finset.univ.filter fun i => x i = .true).card = n + 1 := by omega
      have hsub : uSensitiveCoords (majFun n) x ⊆ Finset.univ.filter fun i => x i = .true := by
        intro i hi
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        by_contra hnot
        have hxi : x i ≠ .true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hupd : n + 1 ≤ (Finset.univ.filter fun j =>
            Function.update x i v j = .true).card := by
          refine h1card.trans (Finset.card_le_card fun j hj => ?_)
          have hjf : x j = .true := (Finset.mem_filter.mp hj).2
          have hji : j ≠ i := fun h => hxi (h ▸ hjf)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Function.update_of_ne hji]⟩
        exact hv (((hmaj_true _).mpr hupd).trans hfx.symm)
      exact (Finset.card_le_card hsub).trans heq.le
  have hs1_ge : n + 1 ≤ uSensitivityFor (majFun n) .true := by
    have h1 := (hmaj_true (ofBitString y1)).mpr (by
      have heq : (Finset.univ.filter fun i => ofBitString y1 i = .true) =
          Finset.univ.filter fun i => y1 i = true := by
        refine Finset.filter_congr fun i _ => ?_
        simp only [ofBitString_apply]
        cases y1 i <;> decide
      rw [heq, hy1_card])
    have hsub : Cslib.BitString.sensitiveCoords (majFun n) y1 ⊆
        uSensitiveCoords (majFun n) (ofBitString y1) := fun i hi => by
      have hs := Cslib.BitString.mem_sensitiveCoords.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .ofBool (!y1 i), ?_⟩
      have heq : Function.update (ofBitString y1) i (.ofBool (!y1 i)) =
          ofBitString (Function.update y1 i (!y1 i)) := by
        funext j; by_cases hji : j = i <;> simp [hji, ofBitString_apply]
      rw [heq, hazardFreeExt_ofBitString, hazardFreeExt_ofBitString]
      exact fun h => hs (Cslib.Logic.Kleene.Value.ofBool_injective h)
    have hcard : n + 1 ≤ (Cslib.BitString.sensitiveCoords (majFun n) y1).card := by
      have hsub' : (Finset.univ.filter fun i => y1 i = true) ⊆
          Cslib.BitString.sensitiveCoords (majFun n) y1 := fun i hi => by
        have hy1i : y1 i = true := (Finset.mem_filter.mp hi).2
        have hupd : (Finset.univ.filter fun j => Function.update y1 i (!y1 i) j = true).card =
          n := by
          have heq : (Finset.univ.filter fun j => Function.update y1 i (!y1 i) j = true) =
              (Finset.univ.filter fun j => y1 j = true).erase i := by
            ext j; by_cases hji : j = i <;> simp [hji, hy1i]
          rw [heq, Finset.card_erase_of_mem hi, hy1_card]; omega
        exact Cslib.BitString.mem_sensitiveCoords.mpr (by
          rw [cslib_isSensitiveCoord_iff]; simp [majFun_apply, hy1_card, hupd])
      exact hy1_card ▸ Finset.card_le_card hsub'
    exact (hcard.trans (Finset.card_le_card hsub)).trans
      (Finset.le_sup (f :=
        uSensitivityAt (majFun n)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  let y0 : Cslib.BitString (2 * n + 1) := fun i => !y1 i
  have hy0_card : (Finset.univ.filter fun i : Fin (2 * n + 1) => y0 i = false).card = n + 1 := by
    have heq : (Finset.univ.filter fun i : Fin (2 * n + 1) => y0 i = false) =
        Finset.univ.filter fun i => y1 i = true := by
      ext i; simp [y0]
    rw [heq, hy1_card]
  have hs0_ge : n + 1 ≤ uSensitivityFor (majFun n) .false := by
    have h0 := (hmaj_false (ofBitString y0)).mpr (by
      have heq : (Finset.univ.filter fun i => ofBitString y0 i = .false) =
          Finset.univ.filter fun i => y0 i = false := by
        refine Finset.filter_congr fun i _ => ?_
        simp only [ofBitString_apply]
        cases y0 i <;> decide
      rw [heq, hy0_card])
    have hsub : (Finset.univ.filter fun i => y0 i = false) ⊆
        uSensitiveCoords (majFun n) (ofBitString y0) := fun i hi => by
      have hy0i : y0 i = false := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .true, ?_⟩
      have heq : Function.update (ofBitString y0) i .true =
          ofBitString (Function.update y0 i true) := by
        funext j; by_cases hji : j = i <;> simp [hji, ofBitString_apply]
      rw [heq, hazardFreeExt_ofBitString, hazardFreeExt_ofBitString]
      have hupd : (Finset.univ.filter fun j => Function.update y0 i true j = false).card = n := by
        have hset : (Finset.univ.filter fun j => Function.update y0 i true j = false) =
            (Finset.univ.filter fun j => y0 j = false).erase i := by
          ext j; by_cases hji : j = i <;> simp [hji, hy0i]
        rw [hset, Finset.card_erase_of_mem hi, hy0_card]; omega
      have hsp0 := hcard_split y0
      have hsp1 := hcard_split (Function.update y0 i true)
      have h1 : majFun n y0 = false := by
        simp only [majFun_apply, decide_eq_false_iff_not]; omega
      have h2 : majFun n (Function.update y0 i true) = true := by
        simp only [majFun_apply, decide_eq_true_eq]; omega
      rw [h1, h2]; decide
    exact (hy0_card ▸ Finset.card_le_card hsub).trans
      (Finset.le_sup (f :=
        uSensitivityAt (majFun n)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
  exact ⟨hs_eq, le_antisymm hs0_le hs0_ge, le_antisymm hs1_le hs1_ge, hsu_eq⟩

/-! ## Appendix B: Alternative Definitions of Sensitivity (`app:alternative-sen`) -/

/-- Stable sensitivity at `x` (Definition B.1 of `arXiv:2507.00148`): number of definite bits of `x`
that can individually be changed to `unknown` to make `f̃` output `unknown`. -/
def stableSensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    x i ≠ .unknown ∧ hazardFreeExt f (Function.update x i .unknown) = .unknown).card

/-- One-sided stable sensitivity `stbs^(b)(f)` for definite `b ∈ {0, 1}`. -/
def stableSensitivityFor {n : ℕ} (f : Cslib.BooleanFunction n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x : K3String n => hazardFreeExt f x = .ofBool b).sup
    (stableSensitivityAt f)

/-- Stable sensitivity `stbs(f) = max_{x : f̃(x) ∈ {0,1}} stbs(f, x)`. -/
def stableSensitivity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  (Finset.univ.filter fun x : K3String n => hazardFreeExt f x ≠ .unknown).sup
    (stableSensitivityAt f)

/-- Stability sensitivity at `x` (Definition B.2 of `arXiv:2507.00148`): number of indices `i`
where flipping `x i` between definite and `unknown` flips `f̃` between definite and `unknown`. -/
def stabilitySensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    ∃ v : K3, (x i = .unknown ↔ v ≠ .unknown) ∧
      (hazardFreeExt f x = .unknown ↔ hazardFreeExt f (Function.update x i v) ≠ .unknown)).card

/-- One-sided stability sensitivity `stys^(b)(f)` for `b ∈ K3`. -/
def stabilitySensitivityFor {n : ℕ} (f : Cslib.BooleanFunction n) (b : K3) : ℕ :=
  (Finset.univ.filter fun x : K3String n => hazardFreeExt f x = b).sup (stabilitySensitivityAt f)

/-- Stability sensitivity `stys(f) = max_x stys(f, x)`. -/
def stabilitySensitivity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  Finset.univ.sup (stabilitySensitivityAt f)

/-- **Claim B.3 (`app:alternative-sen`) of `arXiv:2507.00148`**:
`stbs^(b)(f) = stys^(b)(f) = s_u^(b)(f)` for `b ∈ {0, 1}` and `stys^(u)(f) ≤ s_u^(u)(f)`. -/
theorem claim_alt_sensitivity {n : ℕ} (f : Cslib.BooleanFunction n) :
    (∀ b : Bool,
      stableSensitivityFor f b = stabilitySensitivityFor f (.ofBool b) ∧
        stabilitySensitivityFor f (.ofBool b) = uSensitivityFor f (.ofBool b)) ∧
    stabilitySensitivityFor f .unknown ≤ uSensitivityFor f .unknown := by
  have hpt_eq : ∀ (x : K3String n) (b : Bool), hazardFreeExt f x = .ofBool b →
      stableSensitivityAt f x = stabilitySensitivityAt f x := by
    intro x b hfx
    unfold stableSensitivityAt stabilitySensitivityAt
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfx,
      Cslib.Logic.Kleene.Value.ofBool_ne_unknown, false_iff, not_not]
    constructor
    · rintro ⟨hxi, hu⟩
      exact ⟨.unknown, by simp [hxi], hu⟩
    · rintro ⟨v, hxv, hu⟩
      cases hxi : x i with
      | unknown =>
        exfalso
        have hle : InfoLEVec x (Function.update x i v) := fun j => by
          by_cases hji : j = i
          · subst hji; rw [hxi]; exact Cslib.Logic.Kleene.Value.unknown_infoLE _
          · simp [hji, Cslib.Logic.Kleene.Value.InfoLE.refl]
        have hmono := hazardFreeExt_mono f hle
        rw [hfx, hu, Cslib.Logic.Kleene.Value.ofBool_infoLE_iff] at hmono
        exact Cslib.Logic.Kleene.Value.ofBool_ne_unknown b hmono.symm
      | false =>
        have hv : v = .unknown := by
          by_contra hne
          have h := hxv.mpr hne; rw [hxi] at h; cases h
        exact ⟨by simp, hv ▸ hu⟩
      | true =>
        have hv : v = .unknown := by
          by_contra hne
          have h := hxv.mpr hne; rw [hxi] at h; cases h
        exact ⟨by simp, hv ▸ hu⟩
  have hpt_le : ∀ x : K3String n, stabilitySensitivityAt f x ≤ uSensitivityAt f x := fun x => by
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨v, _, hflip⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, fun heq => ?_⟩
    cases hx : hazardFreeExt f x with
    | unknown => exact (hflip.mp hx) (heq.trans hx)
    | false =>
      have h := hflip.mpr (by rw [heq, hx]; decide); rw [hx] at h; cases h
    | true =>
      have h := hflip.mpr (by rw [heq, hx]; decide); rw [hx] at h; cases h
  refine ⟨fun b => ?_, Finset.sup_mono_fun fun x _ => hpt_le x⟩
  have h1 : stableSensitivityFor f b = stabilitySensitivityFor f (.ofBool b) := by
    unfold stableSensitivityFor stabilitySensitivityFor
    refine Finset.sup_congr rfl fun x hx => hpt_eq x b (Finset.mem_filter.mp hx).2
  have h2 : stabilitySensitivityFor f (.ofBool b) ≤ uSensitivityFor f (.ofBool b) :=
    Finset.sup_mono_fun fun x _ => hpt_le x
  have h3 : uSensitivityFor f (.ofBool b) ≤ stableSensitivityFor f b := by
    cases b with
    | false =>
      refine Finset.sup_le fun x hx => ?_
      have hfx := (Finset.mem_filter.mp hx).2
      obtain ⟨p, hp, hle⟩ := (thm_senstr f).2.1 x hfx
      have hsub : uSensitiveCoords f (ofPartial p) ⊆
          Finset.univ.filter fun i => ofPartial p i ≠ .unknown ∧
            hazardFreeExt f (Function.update (ofPartial p) i .unknown) = .unknown := by
        intro i hi
        have ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        have hip : i ∈ Cslib.QueryComplexity.support p := by
          by_contra hnot
          have hpi : p i = none := by
            rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hnot
            cases h : p i with
            | none => rfl
            | some c => exact absurd ⟨c, h⟩ hnot
          have hle' : InfoLEVec (ofPartial p) (Function.update (ofPartial p) i v) := fun j => by
            by_cases hji : j = i
            · subst hji; simp [ofPartial_apply, hpi]
            · simp [hji, Cslib.Logic.Kleene.Value.InfoLE.refl]
          have hmono := hazardFreeExt_mono f hle'
          rw [isImplicate_iff_hazardFreeExt.mp hp.1,
            Cslib.Logic.Kleene.Value.false_infoLE_iff] at hmono
          exact hv (hmono.trans (isImplicate_iff_hazardFreeExt.mp hp.1).symm)
        have hpi_ne : ofPartial p i ≠ .unknown := by
          rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hip
          obtain ⟨c, hc⟩ := hip
          simp [ofPartial_apply, hc]
        have hu_eq : hazardFreeExt f (Function.update (ofPartial p) i .unknown) = .unknown := by
          have hne_f : hazardFreeExt f (Function.update (ofPartial p) i .unknown) ≠ .false := by
            intro heq
            let q := Function.update p i none
            have hofq : ofPartial q = Function.update (ofPartial p) i .unknown := by
              funext j; by_cases hji : j = i <;> simp [ofPartial_apply, q, hji]
            have hqp : q = p := hp.2 q (fun j c hj => by
              by_cases hji : j = i
              · subst hji; simp [q] at hj
              · simpa [q, hji] using hj) (isImplicate_iff_hazardFreeExt.mpr (hofq ▸ heq))
            have : p i = none := by have := congrFun hqp i; simpa [q] using this.symm
            rw [Cslib.QueryComplexity.mem_support, this] at hip; simp at hip
          have hne_t : hazardFreeExt f (Function.update (ofPartial p) i .unknown) ≠ .true := by
            intro heq
            have hle' : InfoLEVec (Function.update (ofPartial p) i .unknown) (ofPartial p) :=
              fun j => by
                by_cases hji : j = i
                · subst hji; simp
                · simp [hji, Cslib.Logic.Kleene.Value.InfoLE.refl]
            have hmono := hazardFreeExt_mono f hle'
            rw [heq, isImplicate_iff_hazardFreeExt.mp hp.1,
              Cslib.Logic.Kleene.Value.true_infoLE_iff] at hmono
            exact absurd hmono (by decide)
          cases h : hazardFreeExt f (Function.update (ofPartial p) i .unknown) <;> simp_all
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi_ne, hu_eq⟩
      exact (hle.trans (Finset.card_le_card hsub)).trans
        (Finset.le_sup (f := stableSensitivityAt f) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isImplicate_iff_hazardFreeExt.mp hp.1⟩))
    | true =>
      refine Finset.sup_le fun x hx => ?_
      have hfx := (Finset.mem_filter.mp hx).2
      obtain ⟨p, hp, hle⟩ := (thm_senstr f).1 x hfx
      have hsub : uSensitiveCoords f (ofPartial p) ⊆
          Finset.univ.filter fun i => ofPartial p i ≠ .unknown ∧
            hazardFreeExt f (Function.update (ofPartial p) i .unknown) = .unknown := by
        intro i hi
        have ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
        have hip : i ∈ Cslib.QueryComplexity.support p := by
          by_contra hnot
          have hpi : p i = none := by
            rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hnot
            cases h : p i with
            | none => rfl
            | some c => exact absurd ⟨c, h⟩ hnot
          have hle' : InfoLEVec (ofPartial p) (Function.update (ofPartial p) i v) := fun j => by
            by_cases hji : j = i
            · subst hji; simp [ofPartial_apply, hpi]
            · simp [hji, Cslib.Logic.Kleene.Value.InfoLE.refl]
          have hmono := hazardFreeExt_mono f hle'
          rw [isImplicant_iff_hazardFreeExt.mp hp.1,
            Cslib.Logic.Kleene.Value.true_infoLE_iff] at hmono
          exact hv (hmono.trans (isImplicant_iff_hazardFreeExt.mp hp.1).symm)
        have hpi_ne : ofPartial p i ≠ .unknown := by
          rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hip
          obtain ⟨c, hc⟩ := hip
          simp [ofPartial_apply, hc]
        have hu_eq : hazardFreeExt f (Function.update (ofPartial p) i .unknown) = .unknown := by
          have hne_t : hazardFreeExt f (Function.update (ofPartial p) i .unknown) ≠ .true := by
            intro heq
            let q := Function.update p i none
            have hofq : ofPartial q = Function.update (ofPartial p) i .unknown := by
              funext j; by_cases hji : j = i <;> simp [ofPartial_apply, q, hji]
            have hqp : q = p := hp.2 q (fun j c hj => by
              by_cases hji : j = i
              · subst hji; simp [q] at hj
              · simpa [q, hji] using hj) (isImplicant_iff_hazardFreeExt.mpr (hofq ▸ heq))
            have : p i = none := by have := congrFun hqp i; simpa [q] using this.symm
            rw [Cslib.QueryComplexity.mem_support, this] at hip; simp at hip
          have hne_f : hazardFreeExt f (Function.update (ofPartial p) i .unknown) ≠ .false := by
            intro heq
            have hle' : InfoLEVec (Function.update (ofPartial p) i .unknown) (ofPartial p) :=
              fun j => by
                by_cases hji : j = i
                · subst hji; simp
                · simp [hji, Cslib.Logic.Kleene.Value.InfoLE.refl]
            have hmono := hazardFreeExt_mono f hle'
            rw [heq, isImplicant_iff_hazardFreeExt.mp hp.1,
              Cslib.Logic.Kleene.Value.false_infoLE_iff] at hmono
            exact absurd hmono (by decide)
          cases h : hazardFreeExt f (Function.update (ofPartial p) i .unknown) <;> simp_all
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi_ne, hu_eq⟩
      exact (hle.trans (Finset.card_le_card hsub)).trans
        (Finset.le_sup (f := stableSensitivityAt f) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isImplicant_iff_hazardFreeExt.mp hp.1⟩))
  exact ⟨h1, le_antisymm h2 (h1 ▸ h3)⟩

/-- **Corollary of Appendix B (L1172)**: `s_u(f) ≤ 2 * stbs(f)` and `stbs(f) ≤ stys(f) ≤ s_u(f)`. -/
theorem alt_sensitivity_linear_equiv {n : ℕ} (f : Cslib.BooleanFunction n) :
    uSensitivity f ≤ 2 * stableSensitivity f ∧
      stableSensitivity f ≤ stabilitySensitivity f ∧
      stabilitySensitivity f ≤ uSensitivity f := by
  have ⟨hfor, hu_le⟩ := claim_alt_sensitivity f
  have hstbs_eq : stableSensitivity f =
      max (stableSensitivityFor f false) (stableSensitivityFor f true) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun x hx => ?_
      have hne := (Finset.mem_filter.mp hx).2
      cases hfx : hazardFreeExt f x with
      | unknown => exact absurd hfx hne
      | false =>
        exact (Finset.le_sup (f := stableSensitivityAt f)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans (le_max_left _ _)
      | true =>
        exact (Finset.le_sup (f := stableSensitivityAt f)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans (le_max_right _ _)
    · refine max_le (Finset.sup_mono fun x hx => ?_) (Finset.sup_mono fun x hx => ?_)
      · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by rw [hx.2]; decide⟩
      · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by rw [hx.2]; decide⟩
  have hstbs_le_stys : stableSensitivity f ≤ stabilitySensitivity f := by
    rw [hstbs_eq, (hfor false).1, (hfor true).1]
    exact max_le (Finset.sup_mono (Finset.filter_subset _ _))
      (Finset.sup_mono (Finset.filter_subset _ _))
  have hstys_le_su : stabilitySensitivity f ≤ uSensitivity f := by
    refine Finset.sup_le fun x _ => ?_
    cases hfx : hazardFreeExt f x with
    | unknown =>
      exact ((Finset.le_sup (f := stabilitySensitivityAt f)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans hu_le).trans
        (Finset.sup_mono (Finset.filter_subset _ _))
    | false =>
      exact (Finset.le_sup (f := stabilitySensitivityAt f)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans
        ((hfor false).2.le.trans (Finset.sup_mono (Finset.filter_subset _ _)))
    | true =>
      exact (Finset.le_sup (f := stabilitySensitivityAt f)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans
        ((hfor true).2.le.trans (Finset.sup_mono (Finset.filter_subset _ _)))
  have hsu_le : uSensitivity f ≤ 2 * stableSensitivity f := by
    have ⟨_, _, _, hcc⟩ := thm_sbscc f
    have hsu_u : uSensitivityFor f .unknown ≤
        uSensitivityFor f .false + uSensitivityFor f .true := by
      have h0 : uSensitivityFor f .false = maxPrimeImplicateSize f := by
        rw [← (thm_ccstr f).2.1]
        refine le_antisymm (Finset.sup_mono_fun fun x _ =>
            (uSensitivityAt_le_uBlockSensitivityAt f x).trans
              (uBlockSensitivityAt_le_uCertificateComplexityAt f x)) ?_
        rw [(thm_ccstr f).2.1]
        exact (Finset.sup_le fun p hp => by
          have hp' := mem_primeImplicates.mp hp
          have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) :=
            fun i hi => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicate hp' hi⟩
          exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := uSensitivityAt f)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isImplicate_iff_hazardFreeExt.mp hp'.1⟩)))
      have h1 : uSensitivityFor f .true = maxPrimeImplicantSize f := by
        rw [← (thm_ccstr f).1]
        refine le_antisymm (Finset.sup_mono_fun fun x _ =>
            (uSensitivityAt_le_uBlockSensitivityAt f x).trans
              (uBlockSensitivityAt_le_uCertificateComplexityAt f x)) ?_
        rw [(thm_ccstr f).1]
        exact (Finset.sup_le fun p hp => by
          have hp' := mem_primeImplicants.mp hp
          have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) :=
            fun i hi => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicant hp' hi⟩
          exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := uSensitivityAt f)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isImplicant_iff_hazardFreeExt.mp hp'.1⟩)))
      have hu : uSensitivityFor f .unknown ≤ maxPrimeImplicantSize f + maxPrimeImplicateSize f :=
        (Finset.sup_mono_fun fun x _ => (uSensitivityAt_le_uBlockSensitivityAt f x).trans
          (uBlockSensitivityAt_le_uCertificateComplexityAt f x)).trans
          ((Finset.sup_mono (Finset.filter_subset _ _)).trans (hcc.trans (Nat.sub_le _ _)))
      omega
    have hsu_max : uSensitivity f ≤
        max (uSensitivityFor f .unknown) (max (uSensitivityFor f .false) (uSensitivityFor f .true))
          := by
      refine Finset.sup_le fun x _ => ?_
      cases hfx : hazardFreeExt f x with
      | unknown =>
        exact (Finset.le_sup (f := uSensitivityAt f)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans (le_max_left _ _)
      | false =>
        exact (Finset.le_sup (f := uSensitivityAt f)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      | true =>
        exact (Finset.le_sup (f := uSensitivityAt f)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    have h0eq : uSensitivityFor f .false = stableSensitivityFor f false :=
      ((hfor false).1.trans (hfor false).2).symm
    have h1eq : uSensitivityFor f .true = stableSensitivityFor f true :=
      ((hfor true).1.trans (hfor true).2).symm
    rw [hstbs_eq]
    omega
  exact ⟨hsu_le, hstbs_le_stys, hstys_le_su⟩

end Papers.arxiv_2507_00148
