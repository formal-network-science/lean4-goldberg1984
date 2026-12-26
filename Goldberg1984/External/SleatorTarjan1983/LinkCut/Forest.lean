module

public import Goldberg1984.External.SleatorTarjan1983.DynamicTrees
public import Goldberg1984.External.SleatorTarjan1983.LinkCut.Paths

/-! # The paths of a forest

Facts on the paths from the nodes to the roots of a forest, and on the changes of the forest by the
operations. The node `v` of the forest is the node `v + 1` of the virtual tree, whose `0` stands for
the absence of a node. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Function VTree

namespace Forest

variable {F G : Forest} {k u v w x r : ℕ} {l l' : List ℕ} {c : ℝ}

/-! ### Paths to the root -/

theorem IsPath.unique (h : F.IsPath v l) (h' : F.IsPath v l') : l = l' := by
  induction h generalizing l' with
  | root h =>
    cases h' with
    | root => rfl
    | step h2 => simp [h] at h2
  | step h _ ih =>
    cases h' with
    | root h2 => simp [h] at h2
    | step h2 h3 =>
      obtain rfl := Option.some_inj.1 (h.symm.trans h2)
      rw [ih h3]

theorem IsPath.congr (h : F.IsPath v l) (hG : ∀ x ∈ l, G.parent x = F.parent x) :
    G.IsPath v l := by
  induction h with
  | root h => exact .root ((hG _ (by simp)).trans h)
  | step h _ ih =>
    exact .step ((hG _ (by simp)).trans h) (ih fun x hx => hG x (List.mem_cons_of_mem _ hx))

theorem IsPath.ne_nil (h : F.IsPath v l) : l ≠ [] := by
  cases h <;> simp

theorem IsPath.self_mem (h : F.IsPath v l) : v ∈ l := by
  cases h <;> simp

/-- The nodes of a path other than the last one are not roots. -/
theorem IsPath.mem_dropLast (h : F.IsPath v l) : x ∈ l.dropLast ↔ x ∈ l ∧ F.parent x ≠ none := by
  induction h with
  | root h => simp +contextual [h]
  | step h rest ih =>
    rw [List.dropLast_cons_of_ne_nil rest.ne_nil, List.mem_cons, ih, List.mem_cons]
    constructor
    · rintro (rfl | h1)
      · exact ⟨.inl rfl, by simp [h]⟩
      · exact ⟨.inr h1.1, h1.2⟩
    · rintro ⟨rfl | h1, h2⟩
      · exact .inl rfl
      · exact .inr ⟨h1, h2⟩

/-- The nodes whose path to the root meets the root `r` are closed under the parents and the
children. -/
theorem exists_isPath_iff (hr : F.parent r = none) (h : F.parent v = some w) :
    (∃ l, F.IsPath v l ∧ r ∈ l) ↔ ∃ l, F.IsPath w l ∧ r ∈ l := by
  constructor
  · rintro ⟨l, h1, h2⟩
    cases h1 with
    | root h3 => simp [h3] at h
    | step h3 h4 =>
      obtain rfl := Option.some_inj.1 (h3.symm.trans h)
      obtain rfl | h2 := List.mem_cons.1 h2
      · simp [hr] at h
      · exact ⟨_, h4, h2⟩
  · rintro ⟨l, h1, h2⟩
    exact ⟨_, .step h h1, List.mem_cons_of_mem _ h2⟩

/-! ### The operations -/

theorem IsForest.link (h : F.IsForest k) (hv : v < k) (hw : w < k) (hl : F.IsPath w l)
    (hvl : v ∉ l) : (F.link v w c).IsForest k := by
  refine ⟨fun x y hxy => ?_, fun x hx => ?_⟩
  · simp only [Forest.link, update_apply] at hxy
    split_ifs at hxy with e
    · obtain rfl := Option.some_inj.1 hxy
      exact ⟨e ▸ hv, hw⟩
    · exact h.lt x y hxy
  · have hw' : (F.link v w c).IsPath w l := hl.congr fun x hx => by
      simp only [Forest.link]
      exact update_of_ne (ne_of_mem_of_not_mem hx hvl) ..
    obtain ⟨m, hm⟩ := h.path x hx
    clear hx
    induction hm with
    | @root x h1 =>
      by_cases e : x = v
      · subst e
        exact ⟨_, .step (by simp [Forest.link]) hw'⟩
      · exact ⟨_, .root (by simpa [Forest.link, e] using h1)⟩
    | @step x y m h1 _ ih =>
      by_cases e : x = v
      · subst e
        exact ⟨_, .step (by simp [Forest.link]) hw'⟩
      · obtain ⟨m', hm'⟩ := ih
        exact ⟨_, .step (by simpa [Forest.link, e] using h1) hm'⟩

theorem IsForest.cut (h : F.IsForest k) : (F.cut v).IsForest k := by
  refine ⟨fun x y hxy => ?_, fun x hx => ?_⟩
  · simp only [Forest.cut, update_apply] at hxy
    split_ifs at hxy with e
    exact h.lt x y hxy
  · obtain ⟨m, hm⟩ := h.path x hx
    clear hx
    induction hm with
    | @root x h1 =>
      exact ⟨_, .root (by simp only [Forest.cut, update_apply]; split_ifs <;> simp [h1])⟩
    | @step x y m h1 _ ih =>
      by_cases e : x = v
      · exact ⟨_, .root (by simp [Forest.cut, e])⟩
      · obtain ⟨m', hm'⟩ := ih
        exact ⟨_, .step (by simpa [Forest.cut, e] using h1) hm'⟩

theorem IsForest.add (h : F.IsForest k) : (F.add l c).IsForest k :=
  ⟨h.lt, fun v hv => (h.path v hv).imp fun _ hp => hp.congr fun _ _ => rfl⟩

/-! ### The parents in the virtual tree -/

/-- The parent of the node `x = v + 1` of the virtual tree in the forest, and `0` for a root. -/
def up (F : Forest) (x : ℕ) : ℕ :=
  match F.parent (x - 1) with
  | none => 0
  | some w => w + 1

theorem up_eq_zero : F.up x = 0 ↔ F.parent (x - 1) = none := by
  unfold up
  split <;> simp_all

theorem up_eq_succ : F.up x = w + 1 ↔ F.parent (x - 1) = some w := by
  unfold up
  split <;> simp_all

theorem up_of_ne (hx : F.up x ≠ 0) : ∃ w, F.parent (x - 1) = some w ∧ F.up x = w + 1 := by
  cases h : F.parent (x - 1) with
  | none => exact absurd (up_eq_zero.2 h) hx
  | some w => exact ⟨w, rfl, up_eq_succ.2 h⟩

theorem up_link (hx : x ≠ 0) : (F.link v w c).up x = if x = v + 1 then w + 1 else F.up x := by
  unfold up
  by_cases e : x = v + 1
  · subst e
    simp [Forest.link]
  · have : x - 1 ≠ v := by omega
    simp [Forest.link, e, this]

theorem up_cut (hx : x ≠ 0) : (F.cut v).up x = if x = v + 1 then 0 else F.up x := by
  unfold up
  by_cases e : x = v + 1
  · subst e
    simp [Forest.cut]
  · have : x - 1 ≠ v := by omega
    simp [Forest.cut, e, this]

/-- A path of the virtual tree from a root down to the node `v + 1` is the path of the forest from
`v` to the root of its tree. -/
theorem isPath_of_links (hl : ∀ a ∈ l, a ≠ 0) (h : Links F.up 0 (l ++ [v + 1])) :
    F.IsPath v ((l ++ [v + 1]).reverse.map (· - 1)) := by
  induction l using List.reverseRecOn generalizing v with
  | nil => exact .root (up_eq_zero.1 h.1)
  | append_singleton l a ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hl a (by simp))
    rw [List.append_assoc, List.singleton_append, links_append] at h
    have h1 := ih (fun a ha => hl a (by simp [ha])) h.1
    have h2 : F.parent v = some b := up_eq_succ.1 h.2.1
    simpa using IsPath.step h2 h1

end Forest

end External.SleatorTarjan1983
