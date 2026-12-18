#!/usr/bin/env bash
# Bitwuzla, but it answers queries about the input of InvOrder.a or InvSharedOrder.a 3 s
# late, so that tests can make a later query finish first. It reads up to check-sat
# before waiting, and passes the rest of the conversation (get-value) through.
query=""
while IFS= read -r line; do
  query+="$line"$'\n'
  [[ $line == "(check-sat)" ]] && break
done
[[ $query == *'Order_a_'* ]] && sleep 3
# exec, so that killing this process kills the solver.
exec bitwuzla "$@" < <(printf "%s" "$query"; exec cat)
