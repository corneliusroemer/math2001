.. _constructive_division_algorithm:

The Division Algorithm
----------------------

.. _constructive_division_algorithm_def:

Definition
~~~~~~~~~~

Consider the functions :math:`\operatorname{mod}` and :math:`\operatorname{div}` defined recursively
on the integers by,

.. math::

   \operatorname{mod}(n, d)&=
   \begin{cases}
   \operatorname{mod}(n + d, d),&nd<0\\
   \operatorname{mod}(n - d, d),&0< d(n-d)\\
   0,&n=d\\
   n,&0\le nd\le d^2\text{ and }n\ne d
   \end{cases}\\
   \operatorname{div}(n, d)&=
   \begin{cases}
   \operatorname{div}(n + d, d)-1,&nd<0\\
   \operatorname{div}(n - d, d)+1,&0< d(n-d)\\
   1,&n=d\\
   0,&0\le nd\le d^2\text{ and }n\ne d
   \end{cases}

The idea will be that :math:`\operatorname{div}` computes the quotient of :math:`n` by :math:`d`
(in the elementary-school sense where we produce an integer rather than continuing into decimal
places), and :math:`\operatorname{mod}` computes the remainder of :math:`n` on division by
:math:`d`.   For example,

.. math::

   &
   &
   &\qquad
   &
   &\operatorname{mod}(11,4)
   &
   &\qquad
   &
   &\operatorname{div}(11,4)

   0&<4(11-4)
   &
   &\qquad
   &
   & =\operatorname{mod}(7,4)
   &
   &\qquad
   &
   & =\operatorname{div}(7,4)+1

   0&<4(7-4)
   &
   &\qquad
   &
   &=\operatorname{mod}(3,4)
   &
   &\qquad
   &
   &=(\operatorname{div}(3,4)+1)+1

   0\le 3\cdot 4\le 4^2,3&\ne 4
   &
   &\qquad
   &
   &=3
   &
   &\qquad
   &
   &=(0+1)+1

   &
   &
   &
   &
   &
   &
   &
   &
   &=2.

These definitions are *well-founded* because each step of the definition depends only on previous
terms :math:`\operatorname{mod}(n, d)`, :math:`\operatorname{div}(n, d)` for which the expression
:math:`2n - d` is strictly smaller in absolute value.  (This is not very obvious, although Lean can
prove it automatically.  As a sanity check,

.. math::

   2 \cdot 11 - 4 = 18\\
   2 \cdot 7 - 4 = 10\\
   2 \cdot 3 - 4 = 2

which decreases strictly.) Here is how this looks in Lean, with the well-foundedness explanation
expressed using the syntax ``termination_by``, as in :numref:`Definition %s <pascal_def>`.

.. code-block:: lean

   def fmod (n d : ℤ) : ℤ :=
     if n * d < 0 then
       fmod (n + d) d
     else if h2 : 0 < d * (n - d) then
       fmod (n - d) d
     else if h3 : n = d then
       0
     else
       n
   termination_by _ n d => 2 * n - d

   def fdiv (n d : ℤ) : ℤ :=
     if n * d < 0 then
       fdiv (n + d) d - 1
     else if 0 < d * (n - d) then
       fdiv (n - d) d + 1
     else if h3 : n = d then
       1
     else
       0
   termination_by _ n d => 2 * n - d

Let's check they do what they're supposed to:

.. code-block:: lean

   #eval fmod 11 4 -- infoview displays `3`
   #eval fdiv 11 4 -- infoview displays `2`

Compute a few examples yourself (checking your work with Lean) and see if you believe that
:math:`\operatorname{div}` and :math:`\operatorname{mod}` are producing "quotient" and "remainder".
Now let's make that rigorous.

.. _mod_add_div:

Example
~~~~~~~

.. admonition:: Theorem

   For any integers :math:`n` and :math:`d`, we have that
   :math:`\operatorname{mod}(n, d) + d \cdot \operatorname{div}(n, d) = n`.

.. admonition:: Proof

   We prove this by strong induction relative to the expression :math:`2n - d`.  Suppose that for all
   integers :math:`m` and :math:`c` with :math:`|2m - c|<|2n-d|`, it is true that
   :math:`\operatorname{mod}(m, c) + c \cdot \operatorname{div}(m, c) = m`.

   **Case 1** (:math:`nd<0`): Then by the inductive hypothesis

   .. math::

      \operatorname{mod}(n+d, d) + d \cdot \operatorname{div}(n+d, d) = n+d,

   so

   .. math::

      \operatorname{mod}(n, d) + d \cdot \operatorname{div}(n, d)
      &=\operatorname{mod}(n+d, d) + d \cdot (\operatorname{div}(n+d, d) -1)\\
      &=(\operatorname{mod}(n+d, d) + d \cdot \operatorname{div}(n+d, d))-d\\
      &=(n+d)-d\\
      &=n.

   **Case 2** (:math:`0<d(n-d)`): Then by the inductive hypothesis

   .. math::

      \operatorname{mod}(n-d, d) + d \cdot \operatorname{div}(n-d, d) = n-d,

   so

   .. math::

      \operatorname{mod}(n, d) + d \cdot \operatorname{div}(n, d)
      &=\operatorname{mod}(n-d, d) + d \cdot (\operatorname{div}(n-d, d) +1)\\
      &=(\operatorname{mod}(n-d, d) + d \cdot \operatorname{div}(n-d, d))+d\\
      &=(n-d)+d\\
      &=n.

   **Case 3** (:math:`n=d`): Then

   .. math::

      \operatorname{mod}(n, d) + d \cdot \operatorname{div}(n, d)
      &=0 + d\cdot 1\\
      &=d\\
      &=n.

   **Case 4**: In this case,

   .. math::

      \operatorname{mod}(n, d) + d \cdot \operatorname{div}(n, d)
      &=n + d\cdot 0\\
      &=n.

.. code-block:: lean

   theorem fmod_add_fdiv (n d : ℤ) : fmod n d + d * fdiv n d = n := by
     rw [fdiv, fmod]
     split_ifs with h1 h2 h3 <;> push_neg at *
     · -- case `n * d < 0`
       have IH := fmod_add_fdiv (n + d) d -- inductive hypothesis
       calc fmod (n + d) d + d * (fdiv (n + d) d - 1)
           = (fmod (n + d) d + d * fdiv (n + d) d) - d := by ring
         _ = (n + d) - d := by rw [IH]
         _ = n := by ring
     · -- case `0 < d * (n - d)`
       have IH := fmod_add_fdiv (n - d) d -- inductive hypothesis
       calc fmod (n - d) d + d * (fdiv (n - d) d + 1)
           = (fmod (n - d) d + d * fdiv (n - d) d) + d := by ring
           _ = n := by addarith [IH]
     · -- case `n = d`
       calc 0 + d * 1 = d := by ring
         _ = n := by rw [h3]
     · -- last case
       ring
   termination_by _ n d => 2 * n - d

.. _mod_nonneg:

Example
~~~~~~~

.. admonition:: Theorem

   For any integers :math:`n` and :math:`d`, with :math:`d` positive, we have that
   :math:`\operatorname{mod}(n, d)` is nonnegative.

.. admonition:: Proof

   We prove this by strong induction relative to the expression :math:`2n - d`.  Suppose that for all
   integers :math:`m` and :math:`c` with :math:`c` positive and :math:`|2m - c|<|2n-d|`, it is true
   that :math:`\operatorname{mod}(m, c)` is nonnegative.

   **Case 1** (:math:`nd<0`): Then by the inductive hypothesis
   :math:`\operatorname{mod}(n, d)=\operatorname{mod}(n + d, d)\geq 0`.

   **Case 2** (:math:`0<d(n-d)`): Then by the inductive hypothesis
   :math:`\operatorname{mod}(n, d)=\operatorname{mod}(n - d, d)\geq 0`.

   **Case 3** (:math:`n=d`): Then :math:`\operatorname{mod}(n, d)= 0`, so
   :math:`\operatorname{mod}(n, d)\geq 0`.

   **Case 4** (:math:`0\le nd\le d^2` and :math:`n\ne d`): Then since
   :math:`0\le nd` and by hypothesis :math:`0<d`, we have that
   :math:`\operatorname{mod}(n, d)=n\geq 0`.

.. code-block:: lean

   theorem fmod_nonneg_of_pos (n : ℤ) {d : ℤ} (hd : 0 < d) : 0 ≤ fmod n d := by
     rw [fmod]
     split_ifs with h1 h2 h3 <;> push_neg at *
     · -- case `n * d < 0`
       have IH := fmod_nonneg_of_pos (n + d) hd -- inductive hypothesis
       apply IH
     · -- case `0 < d * (n - d)`
       have IH := fmod_nonneg_of_pos (n - d) hd -- inductive hypothesis
       apply IH
     · -- case `n = d`
       extra
     · -- last case
       cancel d at h1
   termination_by _ n d hd => 2 * n - d

.. _mod_lt:

Example
~~~~~~~

.. admonition:: Theorem

   For any integers :math:`n` and :math:`d`, with :math:`d` positive, we have that
   :math:`\operatorname{mod}(n, d)<d`.

.. admonition:: Proof

   We prove this by strong induction relative to the expression :math:`2n - d`.  Suppose that for all
   integers :math:`m` and :math:`c` with :math:`c` positive and :math:`|2m - c|<|2n-d|`, it is true
   that :math:`\operatorname{mod}(m, c)<c`.

   **Case 1** (:math:`nd<0`): Then by the inductive hypothesis
   :math:`\operatorname{mod}(n, d)=\operatorname{mod}(n + d, d)<d`.

   **Case 2** (:math:`0<d(n-d)`): Then by the inductive hypothesis
   :math:`\operatorname{mod}(n, d)=\operatorname{mod}(n - d, d)<d`.

   **Case 3** (:math:`n=d`): Then :math:`\operatorname{mod}(n, d)= 0<d` by hypothesis.

   **Case 4** (:math:`0\le nd\le d^2` and :math:`n\ne d`): We have that :math:`n-d\le 0`, since
   :math:`d(n-d)\le 0` and by hypothesis :math:`0<d`. Therefore :math:`n\le d`. Also, by hypothesis,
   :math:`n\ne d`.  Combining these, we have that :math:`\operatorname{mod}(n, d)= n<d`.

.. code-block:: lean

   theorem fmod_lt_of_pos (n : ℤ) {d : ℤ} (hd : 0 < d) : fmod n d < d := by
     rw [fmod]
     split_ifs with h1 h2 h3 <;> push_neg at *
     · -- case `n * d < 0`
       have IH := fmod_lt_of_pos (n + d) hd -- inductive hypothesis
       apply IH
     · -- case `0 < d * (n - d)`
       have IH := fmod_lt_of_pos (n - d) hd -- inductive hypothesis
       apply IH
     · -- case `n = d`
       apply hd
     · -- last case
       have h4 :=
       calc 0 ≤ - d * (n - d) := by addarith [h2]
         _ = d * (d - n) := by ring
       cancel d at h4
       apply lt_of_le_of_ne
       · addarith [h4]
       · apply h3
   termination_by _ n d hd => 2 * n - d

.. _weak_division_algorithm:

Example
~~~~~~~

Putting this all together, we can prove the following theorem.  This theorem justifies the tactic
``mod_cases``, which we have been using since :numref:`Example %s <first_mod_cases>`: we can list out
just finitely many possibilities for an integer :math:`a`, considered modulo a positive integer
:math:`b`.

.. admonition:: Theorem

   Let :math:`a` and :math:`b` be integers, with :math:`b` positive.   There exists an
   integer :math:`r`, with :math:`0 \le r < b`, such that :math:`a \equiv r\mod b`.

.. admonition:: Proof

   We will show that the integer :math:`\operatorname{mod}(a,b)` has this property.  Indeed, by
   :numref:`Example %s <mod_nonneg>` and :numref:`Example %s <mod_lt>`,
   :math:`0 \le \operatorname{mod}(a,b) < b`, and by :numref:`Example %s <mod_add_div>`,

   .. math::

      \operatorname{mod}(a, b) + b \cdot \operatorname{div}(a, b) = a,

   so

   .. math::

      a-\operatorname{mod}(a, b)=b \cdot \operatorname{div}(a, b),

   so

   .. math::

      a \equiv \operatorname{mod}(a, b)\mod b.

.. code-block:: lean

   example (a b : ℤ) (h : 0 < b) : ∃ r : ℤ, 0 ≤ r ∧ r < b ∧ a ≡ r [ZMOD b] := by
     use fmod a b
     constructor
     · apply fmod_nonneg_of_pos a h
     constructor
     · apply fmod_lt_of_pos a h
     · use fdiv a b
       have Hab : fmod a b + b * fdiv a b = a := fmod_add_fdiv a b
       addarith [Hab]

Exercises
~~~~~~~~~

1. Prove the analogue of  :numref:`Example %s <mod_lt>` for :math:`d` negative:
   For any integers :math:`n` and :math:`d`, with :math:`d` negative, we have that
   :math:`d<\operatorname{mod}(n, d)`.

   .. code-block:: lean

      theorem lt_fmod_of_neg (n : ℤ) {d : ℤ} (hd : d < 0) : d < fmod n d := by
        sorry

2. Consider the function :math:`T` defined recursively on the integers by,

   .. math::

      T(n)=
      \begin{cases}
      T(1-n)+2n-1,&0< n\\
      T(-n),&n< 0\\
      0&n=0.
      \end{cases}

   This recursive definition is well-founded, since its self-references are strictly decreasing in
   :math:`|3n-1|`.

   Prove that for all integers :math:`n`, :math:`T(n)=n^2`.

   .. code-block:: lean

      def T (n : ℤ) : ℤ :=
        if 0 < n then
          T (1 - n) + 2 * n - 1
        else if 0 < - n then
          T (-n)
        else
          0
      termination_by T n => 3 * n - 1

      theorem T_eq (n : ℤ) : T n = n ^ 2 := by
        sorry

3. Let :math:`a` and :math:`b` be integers, with :math:`b` positive.  Prove that there exists a
   unique integer :math:`r` in the range :math:`0 \le r < b`, such that :math:`a\equiv r\mod b`.

   This theorem is an upgrade to :numref:`Example %s <weak_division_algorithm>`, stating uniqueness
   as well as existence.  We stated it without proof in :numref:`Example %s <division_algorithm>`
   (with the Lean name ``Int.existsUnique_modEq_lt``) and have been implicitly using it whenever we
   deduce a contradiction involving "obvious non-congruences", such as in
   :numref:`Example %s <mod_contradictory>`.

   Suggested approach:  Write the following as a stand-alone theorem ``uniqueness`` and prove it,
   somewhat along the lines of the special case proved in
   :numref:`Example %s <division_algorithm>`:

      Let :math:`a` and :math:`b` be integers, with :math:`b` positive. Let :math:`r` and :math:`s`
      be integers, both in the range :math:`0 \le r < b`, :math:`0 \le s < b` and both congruent to
      :math:`a` modulo :math:`b`.  Show that they are equal.

   Then put all the pieces together, combining that with the argument from
   :numref:`Example %s <weak_division_algorithm>`.

   .. code-block:: lean

      theorem uniqueness (a b : ℤ) (h : 0 < b) {r s : ℤ}
          (hr : 0 ≤ r ∧ r < b ∧ a ≡ r [ZMOD b])
          (hs : 0 ≤ s ∧ s < b ∧ a ≡ s [ZMOD b]) : r = s := by
        sorry

      example (a b : ℤ) (h : 0 < b) : ∃! r : ℤ, 0 ≤ r ∧ r < b ∧ a ≡ r [ZMOD b] := by
        sorry
