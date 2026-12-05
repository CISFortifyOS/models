module

public import Mathlib.Data.Finmap

namespace Finmap

public theorem singleton_lookup_some {α β : Type} [DecidableEq α] (k k' : α) (v v' : β) :
  ((∅ : Finmap (fun _ : α => β)).insert k v).lookup k' = some v' → k = k' ∧ v = v' := by
    intro h
    by_cases heq : k = k'
    · subst heq
      rw [lookup_insert] at h
      injections h
      exact ⟨rfl, h⟩
    · rw [← ne_eq] at heq
      rw [lookup_insert_of_ne _ heq.symm] at h
      contradiction

public theorem lookup_some {α β : Type} [DecidableEq α] (t : Finmap (fun _ : α => β)) (k k' : α) (v v' : β) :
  (t.insert k v).lookup k' = some v' → (k = k' ∧ v = v') ∨ t.lookup k' = some v' := by
    intro h
    by_cases heq : k = k'
    · subst heq
      rw [lookup_insert] at h
      injections h
      left
      exact ⟨rfl, h⟩
    · rw [← ne_eq] at heq
      rw [lookup_insert_of_ne _ heq.symm] at h
      right
      assumption
end Finmap
