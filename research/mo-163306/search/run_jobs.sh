#!/usr/bin/env bash
# Run every out/job_*.g in parallel at low priority; wait for all.
cd "$(dirname "$0")/out"
for f in job_*.g; do
  b="${f%.g}"
  nice -n 10 /opt/gap-4.16.1/gap -q -b -o 4g "$f" < /dev/null > "log_$b.txt" 2>&1 &
done
wait
echo ALLDONE
